package cmd

import (
	"bufio"
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"io"
	"strings"
	"time"

	"ferratica/internal/program"
	"ferratica/polynomial"

	"github.com/spf13/cobra"
)

// repl --output json: each input line that the shell reads gives one JSON object. The lines of a block give one together, at its end.

// definitionJSON is a definition of the shell.
type definitionJSON struct {
	Name       string   `json:"name"`
	Function   bool     `json:"function,omitempty"`
	Parameters []string `json:"parameters,omitempty"`
	// Value is the value, or for a function of several statements "do ... end".
	Value      string `json:"value"`
	ValueLaTeX string `json:"value_latex,omitempty"`
}

func definitionAsJSON(d *program.Definition) *definitionJSON {
	out := &definitionJSON{Name: d.Name, Function: d.Function, Parameters: d.Parameters, Value: d.Text}
	if d.Value != nil {
		out.ValueLaTeX = latexString(d.Text)
	}
	return out
}

func streamCatalogue(c *cobra.Command) error {
	s := newReplSession()
	s.evaluate, _ = c.Flags().GetBool("evaluate")
	r := bufio.NewReader(c.InOrStdin())
	enc := json.NewEncoder(c.OutOrStdout())
	enc.SetEscapeHTML(false)
	for {
		line, err := r.ReadString('\n')
		if err != nil && err != io.EOF {
			return err
		}
		ended := err == io.EOF
		line = strings.TrimSpace(line)
		if s.pending == "" && (line == "quit" || line == "exit" || line == "q") {
			return nil
		}
		if line != "" {
			if s.pending != "" {
				line, s.pending = s.pending+"\n"+line, ""
			}
			out, complete := s.answer(c, line)
			if !complete && !ended {
				s.pending = line
			} else if e := enc.Encode(out); e != nil {
				return e
			}
		} else if ended && s.pending != "" {
			out, _ := s.answer(c, s.pending)
			if e := enc.Encode(out); e != nil {
				return e
			}
		}
		if ended {
			return nil
		}
	}
}

// answer is the JSON object for one line. complete is false when the line opens a block that has no end yet; the object then says so.
func (s *replSession) answer(c *cobra.Command, line string) (out *algebraJSON, complete bool) {
	start := time.Now()
	type ending struct {
		out *algebraJSON
		err error
	}
	ends := make(chan ending, 1)
	run := *s
	left := interruptible(func(ctx context.Context) {
		own := &algebraJSON{Status: "ok", Version: buildVersion()}
		run.ctx = ctx
		e := guardedAlgebraOp(func(_ *cobra.Command, _ []string, o *algebraJSON) error { return run.fill(line, o) }, c, nil, own)
		ends <- ending{own, e}
	})
	var answer *algebraJSON
	var err error
	if left {
		s.lang = s.lang.Copy()
		answer, err = &algebraJSON{Status: "unsupported", Version: buildVersion()}, program.ErrStopped
	} else {
		end := <-ends
		answer, err = end.out, end.err
		s.displayMode, s.outputSyntax, s.decimalPlaces = run.displayMode, run.outputSyntax, run.decimalPlaces
	}
	answer.Input = line
	if err != nil {
		answer.place(err)
		if answer.Status == "ok" {
			answer.Status = "error"
		}
		answer.Error = oneLine(err.Error())
	}
	answer.ElapsedSeconds = time.Since(start).Seconds()
	return answer, !errors.Is(err, program.ErrIncomplete)
}

// place tells where in a file or a block an error is.
func (out *algebraJSON) place(err error) {
	if at := new(program.Error); errors.As(err, &at) && (at.Pos.File != "" || at.Pos.Line > 1) {
		out.File, out.Line, out.Column = at.Pos.File, at.Pos.Line, at.Pos.Column
	}
}

// fill answers a line. An error of the language is "error" when the line cannot be read, and "unsupported" when it has no answer. The
// commands of the catalogue have "error" for both, as they always had.
func (s *replSession) fill(line string, out *algebraJSON) error {
	if text, ok := s.settingsLine(line); ok {
		if problem, found := strings.CutPrefix(text, "Error: "); found {
			out.Command = "settings"
			return badInput("%s", problem)
		}
		out.Command, out.Result, out.Text = "settings", text, text
		return nil
	}
	outcomes, pass, err := s.lang.Line(s.context(), callForm(line), s.evaluate)
	if err != nil {
		return out.failed(err)
	}
	if pass == "" {
		var defined []definitionJSON
		for _, o := range outcomes {
			if o.Definition != nil {
				defined = append(defined, *definitionAsJSON(o.Definition))
			}
		}
		if len(outcomes) > 0 {
			fillOutcome(outcomes[len(outcomes)-1], out)
		}
		if len(defined) > 1 {
			out.Definitions = defined
		}
		return nil
	}
	if _, _, matched, err := parseStandaloneCallRepl(pass); matched || err != nil {
		if name, args, ok := shellOnlyCall(pass); ok { // solve of an equation
			return s.fillCommand(name, args, out)
		}
		err := evaluateCatalogue(pass, out)
		s.lang.SetLast(out.Result)
		return err
	}
	if name, args, ok := shellOnlyCall(pass); ok {
		return s.fillCommand(name, args, out)
	}
	if expr, _, _, matched, err := parseSimplifyArgsRepl(pass); matched {
		if err != nil {
			return out.failed(errAlgebraInput{err})
		}
		return s.fillCommand("simplify", []string{expr}, out)
	}
	if text, handled, err := polynomial.TryEvaluateNumericString(pass, s.decimalPlaces); handled {
		if err != nil {
			return errAlgebraInput{err}
		}
		out.Result, out.Value = text, text
		s.lang.SetLastValueOf(pass)
		return nil
	}
	out.Command = "int"
	err = catalogueIntegral(pass, out, &catalogueTracer{out: out, variable: "x"})
	s.lang.SetLast(out.Result)
	return err
}

func (s *replSession) fillCommand(name string, args []string, out *algebraJSON) error {
	err := runShellCommand(name, args, out)
	if err == nil {
		s.lang.SetLast(out.Result)
		out.Value = catalogueValue(out.Result)
	}
	return out.failed(err)
}

// failed sets the status for an error, and gives the error back.
func (out *algebraJSON) failed(err error) error {
	if err == nil {
		return nil
	}
	out.Status, out.Result = "unsupported", ""
	at := new(program.Error)
	if errors.As(err, new(errAlgebraInput)) || errors.As(err, &at) && at.Input {
		out.Status = "error"
	}
	return err
}

// settingsLine answers the lines about the shell itself: help, mode, output and settings.
func (s *replSession) settingsLine(line string) (string, bool) {
	var text bytes.Buffer
	s.out = &text
	defer func() { s.out = nil }()
	if handled, _ := s.handleSetting(line); !handled {
		return "", false
	}
	return strings.TrimSpace(text.String()), true
}

// fillOutcome writes the outcome of a statement.
func fillOutcome(o program.Outcome, out *algebraJSON) {
	if detail, ok := o.Detail.(*algebraJSON); ok {
		*out = *detail
	}
	switch {
	case o.Message != "":
		out.Result = o.Message
	case o.Listed != nil:
		names := make([]string, len(o.Listed))
		for i, d := range o.Listed {
			out.Definitions = append(out.Definitions, *definitionAsJSON(d))
			names[i] = d.Head() + " := " + d.Text
		}
		out.Result = strings.Join(names, "\n")
	case o.Definition != nil:
		out.Definition = definitionAsJSON(o.Definition)
		out.Result = o.Definition.Text
	default:
		out.Result = o.Result
	}
	if o.Value != nil {
		out.Value = catalogueValue(o.Result)
		out.ResultLaTeX = latexString(o.Result)
	}
	if len(o.Conditions) > 0 {
		out.Conditions = o.Conditions
	}
}
