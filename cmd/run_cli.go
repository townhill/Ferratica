package cmd

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"os/signal"
	"strings"
	"time"

	"ferratica/internal/program"

	"github.com/spf13/cobra"
)

const runHelp = `Run a program of the shell's language from a file ("-" reads standard input). Statements are separated by a new
line or by ";", and # starts a comment:
  # squares.bl
  f(x) := x^2 + 1
  s := 0
  for k from 1 to 3 do
    s := s + f(k)
  end
  s                          17
  int(f(x), x)               1/3*x^3 + x
The statements are those of the shell (help language in repl). An expression stands for its value, so that integrals are written
int(f, x). Each statement that has a result prints it.

The program stops at its first error, which names the file, the line and the column; the exit status is then 1. load("FILE") runs
another file, named from the place of the file that loads it. A program can read other programs, and nothing else: there is no
function that writes a file, starts a program or uses the network.

--output json prints one JSON object per statement, with "line" and "column", and the fields of the commands: result, value,
definition ({"name","function","parameters","value"}) for a := 5 and f(x) := ..., and for an error status "error" (the program cannot
be read) or "unsupported" (it has no answer) with "file", "line" and "column".
--time-limit stops the whole run (0, the default: no limit). Each statement is limited to ` + "200000" + ` steps and 1000 calls inside each
other. Ctrl-C stops the run.`

func init() { rootCmd.AddCommand(newRunCommand()) }

func newRunCommand() *cobra.Command {
	c := &cobra.Command{
		Use:           "run FILE",
		Short:         "Run a program of the shell from a file",
		Long:          runHelp,
		Args:          cobra.ExactArgs(1),
		SilenceUsage:  true,
		SilenceErrors: true,
		RunE:          runProgramFile,
	}
	c.Flags().String("output", "text", "Output syntax: text|json")
	c.Flags().Duration("time-limit", 0, "Stop the run after this long (0: no limit)")
	return c
}

// usageError prints an error of the command line and returns it.
func usageError(cmd *cobra.Command, err error) error {
	fmt.Fprintf(cmd.ErrOrStderr(), "Error: %v\n", err)
	return err
}

var errProgramFailed = errors.New("the program stopped at an error")

func runProgramFile(cmd *cobra.Command, args []string) error {
	output, _ := cmd.Flags().GetString("output")
	if output != "text" && output != "json" {
		return usageError(cmd, fmt.Errorf("--output takes text or json, got %q", output))
	}
	file := args[0]
	var text []byte
	var err error
	if file == "-" {
		file = "standard input"
		text, err = io.ReadAll(cmd.InOrStdin())
	} else {
		text, err = os.ReadFile(file)
	}
	if err != nil {
		return usageError(cmd, err)
	}
	ctx, cancel := signal.NotifyContext(context.Background(), os.Interrupt)
	defer cancel()
	if limit, _ := cmd.Flags().GetDuration("time-limit"); limit > 0 {
		ctx, cancel = context.WithTimeout(ctx, limit)
		defer cancel()
	}

	started := time.Now()
	enc := json.NewEncoder(cmd.OutOrStdout())
	enc.SetEscapeHTML(false)
	shell := newReplSession()
	shell.out = cmd.OutOrStdout()
	emit := func(o program.Outcome) {
		if output == "text" {
			shell.show(o)
			return
		}
		out := algebraJSON{Status: "ok", Version: buildVersion()}
		fillOutcome(o, &out)
		out.Input = o.Source
		out.File, out.Line, out.Column = file, o.Pos.Line, o.Pos.Column
		out.ElapsedSeconds, started = time.Since(started).Seconds(), time.Now()
		_ = enc.Encode(out)
	}
	// The engine has no way to interrupt one long operation, so the run is left behind when its time is over.
	outcomes, ended := make(chan program.Outcome), make(chan error, 1)
	go func() {
		defer func() {
			if r := recover(); r != nil {
				ended <- fmt.Errorf("internal error: %v", r)
			}
		}()
		ended <- shell.lang.Run(ctx, file, string(text), func(o program.Outcome) {
			select {
			case outcomes <- o:
			case <-ctx.Done():
			}
		})
	}()
	for err = nil; ; {
		select {
		case o := <-outcomes:
			emit(o)
			continue
		case err = <-ended:
		case <-ctx.Done():
			select {
			case err = <-ended:
			case <-time.After(stopPatience):
				err = program.ErrStopped
				if ctx.Err() == context.DeadlineExceeded {
					err = program.ErrTime
				}
			}
		}
		break
	}
	if err == nil {
		return nil
	}
	if output == "json" {
		out := algebraJSON{Version: buildVersion(), ElapsedSeconds: time.Since(started).Seconds()}
		_ = out.failed(err)
		out.File = file
		out.place(err)
		out.Error = oneLine(err.Error())
		_ = enc.Encode(out)
	} else {
		fmt.Fprintln(cmd.ErrOrStderr(), "Error: "+strings.TrimSpace(placedError(err)))
	}
	return errProgramFailed
}

// placedError is an error with the file, the line and the column of its statement.
func placedError(err error) string {
	if at := new(program.Error); errors.As(err, &at) {
		return at.Pos.String() + ": " + at.Error()
	}
	return err.Error()
}
