package cmd

import (
	"context"
	"errors"
	"fmt"
	"io"
	"os"
	"os/signal"
	"strings"
	"sync"
	"time"

	"ferratica/internal/program"
	"ferratica/polynomial"
)

// Lines of the shell and what surrounds them: the language, blocks over several lines, and Ctrl-C.

// stopPatience is how long a stopped evaluation may take to end by itself. The engine has no way to interrupt one long operation:
// after this time the shell leaves it behind, without its output, and goes on.
const stopPatience = 300 * time.Millisecond

// gatedOutput passes on what is written until it is closed.
type gatedOutput struct {
	mu     sync.Mutex
	closed bool
}

func (g *gatedOutput) Write(p []byte) (int, error) {
	g.mu.Lock()
	defer g.mu.Unlock()
	if g.closed {
		return len(p), nil
	}
	return os.Stdout.Write(p)
}

func (g *gatedOutput) close() {
	g.mu.Lock()
	defer g.mu.Unlock()
	g.closed = true
}

// interruptible runs work until it ends or Ctrl-C stops it, and reports whether it was left behind. The context of work ends with
// Ctrl-C.
func interruptible(work func(ctx context.Context)) (left bool) {
	ctx, cancel := signal.NotifyContext(context.Background(), os.Interrupt)
	defer cancel()
	done := make(chan struct{})
	go func() {
		defer close(done)
		work(ctx)
	}()
	select {
	case <-done:
		return false
	case <-ctx.Done():
	}
	select {
	case <-done:
		return false
	case <-time.After(stopPatience):
		return true
	}
}

// runInput runs one line of the terminal so that Ctrl-C stops it and keeps the session.
func (s *replSession) runInput(input string) (quit bool) {
	gate := &gatedOutput{}
	run := *s
	run.out = gate
	ends := make(chan bool, 1)
	left := interruptible(func(ctx context.Context) {
		run.ctx = ctx
		ends <- runReplLineGuarded(input, run.handleLine)
	})
	if left {
		gate.close()
		s.pending, s.lang = "", s.lang.Copy()
		fmt.Printf("Error: %v\n\n", program.ErrStopped)
		return false
	}
	s.displayMode, s.outputSyntax, s.decimalPlaces, s.pending = run.displayMode, run.outputSyntax, run.decimalPlaces, run.pending
	return <-ends
}

func (s *replSession) context() context.Context {
	if s.ctx == nil {
		return context.Background()
	}
	return s.ctx
}

func (s *replSession) writer() io.Writer {
	if s.out == nil {
		return os.Stdout
	}
	return s.out
}

func (s *replSession) printf(format string, a ...any) { fmt.Fprintf(s.writer(), format, a...) }

// speak gives a line to the language. done is true when it has answered; otherwise the shell reads pass as it always did.
func (s *replSession) speak(input string) (pass string, done bool) {
	outcomes, pass, err := s.lang.Line(s.context(), callForm(input), s.evaluate)
	if errors.Is(err, program.ErrIncomplete) {
		s.pending = input
		return "", true
	}
	for _, o := range outcomes {
		s.show(o)
	}
	if err != nil {
		s.printf("Error: %s\n\n", shellError(err))
		return "", true
	}
	if pass == callForm(input) {
		return input, false
	}
	return pass, pass == ""
}

// callForm writes "simplify x+x" as the call it is.
func callForm(input string) string {
	for _, name := range []string{"simplify ", "simp "} {
		if len(input) > len(name) && strings.EqualFold(input[:len(name)], name) && input[len(name)] != '(' {
			return "simplify(" + strings.TrimSpace(input[len(name):]) + ")"
		}
	}
	if len(input) > 5 && strings.EqualFold(input[:5], "simp(") {
		return "simplify" + input[4:]
	}
	return input
}

// show prints the outcome of a statement.
func (s *replSession) show(o program.Outcome) {
	switch {
	case len(o.Listed) > 0:
		for _, d := range o.Listed {
			s.printf("%s := %s\n", d.Head(), s.rendered(d.Text))
		}
		s.printf("\n")
		return
	case o.Definition != nil:
		s.printf("%s := %s\n", o.Definition.Head(), s.rendered(o.Definition.Text))
	case o.Message != "":
		s.printf("%s\n", o.Message)
	case o.Result == "":
		return
	default:
		text := s.rendered(o.Result)
		if d, ok := o.Detail.(*algebraJSON); ok && d.Text != "" && s.outputSyntax == polynomial.OutputSyntaxText {
			text = d.Text
		}
		s.printf("%s\n", text)
	}
	if len(o.Conditions) > 0 {
		s.printf("conditions: %s\n", strings.Join(o.Conditions, ", "))
	}
	s.printf("\n")
}

func (s *replSession) rendered(text string) string {
	if s.outputSyntax != polynomial.OutputSyntaxLaTeX {
		return text
	}
	if latex, ok := polynomial.ResultLaTeX(text); ok {
		return "$" + latex + "$"
	}
	return text
}

// remember makes the result of a command that the shell printed the value of %.
func (s *replSession) remember(printed string) {
	if s.outputSyntax == polynomial.OutputSyntaxText {
		s.lang.SetLast(assignedValue(printed))
	}
}

// assignedValue is the right side of "name(...) = value", and any other text itself. Equations in the arguments and in the value
// remain.
func assignedValue(printed string) string {
	if open := strings.IndexByte(printed, '('); open > 0 && replIdentifierPattern.MatchString(printed[:open]) {
		if end := matchingParenIndex(printed, open); end > open && strings.HasPrefix(printed[end+1:], " = ") {
			return printed[end+4:]
		}
	}
	return printed
}

// runShellOnly runs a call of a subcommand that the catalogue does not have.
func (s *replSession) runShellOnly(input string) (handled bool) {
	name, args, ok := shellOnlyCall(input)
	if !ok {
		return false
	}
	var out algebraJSON
	if err := runShellCommand(name, args, &out); err != nil {
		s.printf("Error: %v\n\n", err)
		return true
	}
	s.lang.SetLast(out.Result)
	switch {
	case s.outputSyntax == polynomial.OutputSyntaxLaTeX:
		s.printf("%s\n\n", s.rendered(out.Result))
	case out.Text != "":
		s.printf("%s\n\n", out.Text)
	default:
		s.printf("%s(%s) = %s\n\n", name, strings.Join(args, ", "), out.Result)
	}
	return true
}
