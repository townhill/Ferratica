package cmd

import (
	"sort"
	"strings"

	"github.com/chzyer/readline"
)

// replCompleter provides tab completion for REPL commands. It matches
// the current input prefix against all known standalone commands and
// built-in keywords (help, quit, exit, etc.).
type replCompleter struct {
	commands []string // sorted list of all completable command names
}

// newREPLCompleter builds a sorted list of completable command names
// from replStandaloneCommands and a few built-in keywords.
func newREPLCompleter() *replCompleter {
	seen := make(map[string]bool, len(replStandaloneCommands)+20)

	// All standalone commands.
	for cmd := range replStandaloneCommands {
		seen[cmd] = true
	}

	// Built-in keywords that aren't in the standalone map.
	for _, kw := range []string{
		"help", "quit", "exit", "clear", "env", "latex", "text",
		"int", "simplify", "simp", "expand", "definitions", "load", "language",
		"table", "map", "select", "length", "listsum", "listproduct",
	} {
		seen[kw] = true
	}

	for cmd := range algebraCommands {
		if isShellOnlyCommand(cmd) {
			seen[cmd] = true
		}
	}

	cmds := make([]string, 0, len(seen))
	for cmd := range seen {
		cmds = append(cmds, cmd)
	}
	sort.Strings(cmds)

	return &replCompleter{commands: cmds}
}

// Do implements readline.AutoCompleter. It matches the last token of
// the input line against command names using prefix matching.
func (c *replCompleter) Do(line []rune, pos int) (newLine [][]rune, length int) {
	// Extract the token being completed (from the last space/paren to pos).
	lineStr := string(line[:pos])
	start := len(lineStr)
	for start > 0 {
		ch := lineStr[start-1]
		if ch == ' ' || ch == '(' || ch == ',' || ch == '\t' {
			break
		}
		start--
	}
	prefix := strings.ToLower(lineStr[start:])
	if prefix == "" {
		return nil, 0
	}

	var candidates [][]rune
	for _, cmd := range c.commands {
		if strings.HasPrefix(cmd, prefix) {
			// Return only the suffix that needs to be appended.
			suffix := cmd[len(prefix):]
			candidates = append(candidates, []rune(suffix))
		}
	}

	return candidates, len(prefix)
}

// Compile-time check that replCompleter satisfies readline.AutoCompleter.
var _ readline.AutoCompleter = (*replCompleter)(nil)
