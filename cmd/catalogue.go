package cmd

import (
	"bufio"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"sort"
	"strings"
	"time"

	"ferratica/polynomial"
	"github.com/spf13/cobra"
)

// Register after package initialization so entries contributed by help modules
// are present. Keep native flags and aliases, and keep root help compact.
func registerCatalogue() {
	taken := map[string]bool{"help": true, "completion": true}
	for _, c := range rootCmd.Commands() {
		taken[c.Name()] = true
		for _, a := range c.Aliases {
			taken[a] = true
		}
	}
	if taken["call"] {
		return
	}
	replCmd.Flags().String("output", "text", "Use json for one standalone call per input line")
	c := newAlgebraCommand("call 'name(args...)'", "Run a standalone REPL command", "Use --list to list names, including aliases. Example: call 'gradient(x*y,[x,y])' --output json", 0, 1, callCatalogue)
	c.Flags().Bool("list", false, "List standalone REPL commands")
	for name := range replStandaloneCommands {
		if taken[name] {
			continue
		}
		sub := newAlgebraCommand(name+" [arguments...]", "Run "+name+" with REPL arguments", "Pass each argument separately. See also call '"+name+"(...)'.", 0, -1, func(_ *cobra.Command, args []string, out *algebraJSON) error {
			return evaluateCatalogue(name+"("+strings.Join(args, ",")+")", out)
		})
		sub.Hidden = true
	}
}

func callCatalogue(c *cobra.Command, args []string, out *algebraJSON) error {
	list, _ := c.Flags().GetBool("list")
	if list && len(args) == 0 {
		names := make([]string, 0, len(replStandaloneCommands))
		for n := range replStandaloneCommands {
			names = append(names, n)
		}
		sort.Strings(names)
		out.Value = names
		out.Result = strings.Join(names, "\n")
		return nil
	}
	if list || len(args) != 1 {
		return badInput("expected one standalone call or --list")
	}
	return evaluateCatalogue(args[0], out)
}

func evaluateCatalogue(input string, out *algebraJSON) error {
	name, args, matched, err := parseStandaloneCallRepl(input)
	if err != nil {
		return errAlgebraInput{err}
	}
	if !matched {
		return badInput("expected a registered standalone call, see call --list")
	}
	out.Command = name
	out.Arguments = args
	trace := &catalogueTracer{out: out, variable: "x"}
	if err := casesDeclinedByRepl(name, args); err != nil {
		return err // unsupported, not an input error
	}
	if name != "subs" && name != "substitute" {
		if args, err = calculateLists(args, out); err != nil {
			return err // unsupported, as for the commands (list_args.go)
		}
	}
	switch name {
	case "int":
		return catalogueIntegral(input, out, trace)
	case "defint":
		return catalogueDefint(args, out, trace)
	case "iterated_integral", "double_integral", "triple_integral", "volume_integral":
		return catalogueIterated(name, args, out)
	}
	rendered, handled, err := dispatchStandalone(name, args, polynomial.OutputSyntaxText, trace)
	if errors.As(err, new(errListDeclined)) || polynomial.IsDeclined(err) {
		return err
	}
	if err != nil {
		return errAlgebraInput{err}
	}
	if !handled {
		return fmt.Errorf("no handler for %s", name)
	}
	out.Text = rendered
	out.Result = rendered
	// Only unwrap an assignment following a complete call. Equations in
	// arguments and equality signs in the result remain intact.
	if open := strings.IndexByte(rendered, '('); open > 0 && replIdentifierPattern.MatchString(rendered[:open]) {
		if end := matchingParenIndex(rendered, open); end > open && strings.HasPrefix(rendered[end+1:], " = ") {
			out.Result = rendered[end+4:]
		}
	}
	out.Value = catalogueValue(out.Result)
	if name == "solve" || name == "dsolve" {
		if solutions, ok := out.Value.([]any); ok {
			out.Solutions = solutions
		}
	}
	return nil
}

// Preserve exact scalar notation, including large integers and rational numbers.
func catalogueValue(s string) any {
	if s == "true" || s == "false" {
		return s == "true"
	}
	if strings.HasPrefix(s, "{") && strings.HasSuffix(s, "}") {
		// Only convert unambiguous named bindings. Sets and duplicate keys
		// must retain their original notation.
		parts, err := splitTopLevelCSVArgs(s[1 : len(s)-1])
		if err != nil {
			return s
		}
		fields := map[string]any{}
		for _, part := range parts {
			key, v, ok := strings.Cut(part, " = ")
			key = strings.TrimSpace(key)
			if _, exists := fields[key]; exists || !ok || !replIdentifierPattern.MatchString(key) {
				return s
			}
			fields[key] = catalogueValue(strings.TrimSpace(v))
		}
		return fields
	}
	if strings.HasPrefix(s, "[") && strings.HasSuffix(s, "]") {
		inner := strings.TrimSpace(s[1 : len(s)-1])
		if inner == "" {
			return []any{}
		}
		if parts, err := splitTopLevelCSVArgs(inner); err == nil {
			values := make([]any, len(parts))
			for i, p := range parts {
				values[i] = catalogueValue(strings.TrimSpace(p))
			}
			return values
		}
	}
	return s
}

func streamCatalogue(c *cobra.Command) error {
	r := bufio.NewReader(c.InOrStdin())
	enc := json.NewEncoder(c.OutOrStdout())
	enc.SetEscapeHTML(false)
	for {
		line, err := r.ReadString('\n')
		if err != nil && err != io.EOF {
			return err
		}
		line = strings.TrimSpace(line)
		if line == "quit" || line == "exit" || line == "q" {
			return nil
		}
		if line != "" {
			out := algebraJSON{Input: line, Status: "ok", Version: buildVersion()}
			start := time.Now()
			if e := guardedAlgebraOp(func(_ *cobra.Command, _ []string, o *algebraJSON) error { return evaluateCatalogue(line, o) }, c, nil, &out); e != nil {
				out.Status = "error"
				out.Error = oneLine(e.Error())
			}
			out.ElapsedSeconds = time.Since(start).Seconds()
			if e := enc.Encode(out); e != nil {
				return e
			}
		}
		if err == io.EOF {
			return nil
		}
	}
}

func standaloneTracer(capture polynomial.Tracer, blank bool) polynomial.Tracer {
	if capture != nil {
		return capture
	}
	if blank {
		fmt.Println()
	}
	return polynomial.NewConsoleTracer()
}

type catalogueStep struct {
	Title       string   `json:"title"`
	Description string   `json:"description,omitempty"`
	Formula     string   `json:"formula,omitempty"`
	Sections    []string `json:"sections,omitempty"`
}
type catalogueTracer struct {
	polynomial.NoOpTracer
	out      *algebraJSON
	debug    bool
	variable string
	sections []string
}

func (t *catalogueTracer) SetIntegrationVar(v string) { t.variable = v }
func (t *catalogueTracer) GetIntegrationVar() string  { return t.variable }
func (t *catalogueTracer) PushSection(s string)       { t.sections = append(t.sections, s) }
func (t *catalogueTracer) PopSection() {
	if n := len(t.sections); n > 0 {
		t.sections = t.sections[:n-1]
	}
}
func (t *catalogueTracer) AddStep(a, b, c string) {
	t.out.Trace = append(t.out.Trace, catalogueStep{a, b, c, append([]string(nil), t.sections...)})
}

func (t *catalogueTracer) Progress(message string) {
	if t.debug {
		t.AddStep("Progress", message, "")
	}
}

func catalogueIntegral(input string, out *algebraJSON, capture *catalogueTracer) error {
	req, err := parseIntegralArgsRepl(input)
	if err != nil {
		return errAlgebraInput{err}
	}
	var tracer polynomial.Tracer
	if req.EnableTrace {
		capture.debug = req.TraceDebug
		tracer = capture
	}
	mode := polynomial.AlgebraicLogDisplayExplicit
	var steps *polynomial.StepsReport
	var stepsText string
	if req.EnableSteps {
		steps, err = polynomial.IntegrateSteps(req.Expr, req.VarName, mode)
		if err != nil {
			return err
		}
		stepsText = polynomial.RenderStepsText(steps)
		out.Steps = stepsText
	}
	if req.HasBounds {
		report, err := shellDefinite(req.Expr, req.VarName, req.Lower, req.Upper, tracer)
		if err != nil {
			out.Value = ""
			return err
		}
		catalogueDefinite(report, out)
		return nil
	}
	start := time.Now()
	answer, note, oc, err := integrationAnswerOutcome(steps, req.Expr, req.VarName, mode, polynomial.OutputSyntaxText, req.EnableTrace, tracer)
	if err != nil {
		return err
	}
	detail := &integrateJSON{Input: req.Expr, Variable: req.VarName, Status: outcomeStatus(answer, oc), Answer: answer, Note: strings.TrimSpace(note), Version: out.Version, ElapsedSeconds: time.Since(start).Seconds()}
	if detail.Status == "undecided" {
		detail.Answer = polynomial.UndecidedIntegralText
	}
	if detail.Status == "antiderivative" {
		detail.AnswerLaTeX = polynomial.AnswerLaTeX(answer)
	}
	detail.reportOutcome(oc)
	out.Integration = detail
	out.Result = detail.Answer
	out.Value = detail.Answer
	out.Text = strings.TrimSpace(stepsText + "\n" + out.Result + "\n" + note)
	return nil
}
