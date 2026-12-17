package cmd

// Expression arguments read from a file. The kernel limits one command-line argument to
// MAX_ARG_STRLEN (131072 bytes on Linux): a longer argument makes the exec fail with "Argument
// list too long" before the program starts. So an expression argument of the form @path stands for
// the contents of that file, and @- for standard input. No expression of the program's syntax
// starts with @ (the lexer has no such token), so nothing that was readable before changes meaning.

import (
	"context"
	"fmt"
	"io"
	"os"
	"strconv"
	"strings"

	"github.com/spf13/cobra"
)

// exprFileHelp is the paragraph every command that reads expressions adds to its help.
const exprFileHelp = `Any expression argument may be given as @path, which stands for the contents of that file, or as
@-, which reads standard input (once per command). White space around the contents, such as the
final newline, is ignored. Use it for an expression longer than the system's limit on one
argument (128 KiB on Linux). With --output json, "input" echoes the argument as given (@path).`

// exprArgs reads the expression arguments of one run of a command. Standard input can be read
// only once.
type exprArgs struct {
	in        io.Reader
	stdinUsed bool
}

type exprArgsKey struct{}

// beginExprArgs starts a run of cmd: every later exprArgText of the same run shares its standard input.
func beginExprArgs(cmd *cobra.Command) *exprArgs {
	r := &exprArgs{in: cmd.InOrStdin()}
	ctx := cmd.Context()
	if ctx == nil {
		ctx = context.Background()
	}
	cmd.SetContext(context.WithValue(ctx, exprArgsKey{}, r))
	return r
}

// exprArgText is the expression text of one argument of the current run of cmd.
func exprArgText(cmd *cobra.Command, arg string) (string, error) {
	if ctx := cmd.Context(); ctx != nil {
		if r, ok := ctx.Value(exprArgsKey{}).(*exprArgs); ok {
			return r.text(arg)
		}
	}
	return beginExprArgs(cmd).text(arg)
}

// isExprFileArg reports whether arg names a file (@path) or standard input (@-).
func isExprFileArg(arg string) bool {
	return strings.HasPrefix(strings.TrimSpace(arg), "@")
}

// text returns arg itself, or for @path the contents of the file and for @- standard input.
func (r *exprArgs) text(arg string) (string, error) {
	if !isExprFileArg(arg) {
		return arg, nil
	}
	path := strings.TrimPrefix(strings.TrimSpace(arg), "@")
	var data []byte
	var err error
	switch path {
	case "":
		return "", fmt.Errorf("%q: @ is followed by a file name, or by - for standard input", arg)
	case "-":
		if r.stdinUsed {
			return "", fmt.Errorf("@-: standard input can be read only once")
		}
		r.stdinUsed = true
		data, err = io.ReadAll(r.in)
		if err != nil {
			return "", fmt.Errorf("@-: %w", err)
		}
	default:
		if data, err = os.ReadFile(path); err != nil {
			return "", fmt.Errorf("%s: %w", arg, err)
		}
	}
	return strings.TrimSpace(string(data)), nil
}

// quoteBrief quotes s for a message as %q does, keeping only the two ends of a long text: an
// expression read from a file can be megabytes long.
func quoteBrief(s string) string {
	const keep = 60
	if len(s) <= 2*keep+20 {
		return strconv.Quote(s)
	}
	return fmt.Sprintf("%s...%s (%d bytes)", strconv.Quote(s[:keep]), strconv.Quote(s[len(s)-keep:]), len(s))
}

// expandExprArgs replaces every @path and @- of args by its text.
func expandExprArgs(cmd *cobra.Command, args []string) ([]string, error) {
	out := make([]string, len(args))
	for i, a := range args {
		text, err := exprArgText(cmd, a)
		if err != nil {
			return nil, err
		}
		out[i] = text
	}
	return out, nil
}
