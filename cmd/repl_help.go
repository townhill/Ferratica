package cmd

import (
	"fmt"
	"strings"
)

// replCommandHelp holds educational help information for a REPL command.
type replCommandHelpEntry struct {
	Name        string // Command name
	Usage       string // Syntax: "gcd(p, q[, var])"
	Description string // 1-2 sentence description of WHAT it does
	Theory      string // Brief mathematical theory / algorithm explanation
	Example     string // Worked example input
	Output      string // Expected output of the example
	Interpret   string // What the result means (educational interpretation)
	Topic       string // Help topic group
}

// formatCommandHelp renders an educational help box for a command.
func formatCommandHelp(e replCommandHelpEntry) string {
	var b strings.Builder
	title := fmt.Sprintf("  %s — %s", e.Name, e.Description)

	b.WriteString("\n")
	b.WriteString("╔═══════════════════════════════════════════════════════════════════════════╗\n")
	b.WriteString(fmt.Sprintf("║%-75s║\n", title))
	b.WriteString("╠═══════════════════════════════════════════════════════════════════════════╣\n")

	if e.Theory != "" {
		b.WriteString("║                                                                           ║\n")
		for _, line := range wrapText(e.Theory, 71) {
			b.WriteString(fmt.Sprintf("║  %-73s║\n", line))
		}
	}

	b.WriteString("║                                                                           ║\n")
	b.WriteString(fmt.Sprintf("║  Usage: %-67s║\n", e.Usage))

	if e.Example != "" {
		b.WriteString("║                                                                           ║\n")
		b.WriteString("║  Example:                                                                 ║\n")
		b.WriteString(fmt.Sprintf("║    >>> %-68s║\n", e.Example))
	}

	if e.Output != "" {
		for _, line := range strings.Split(e.Output, "\n") {
			b.WriteString(fmt.Sprintf("║    %-71s║\n", line))
		}
	}

	if e.Interpret != "" {
		b.WriteString("║                                                                           ║\n")
		for _, line := range wrapText(e.Interpret, 71) {
			b.WriteString(fmt.Sprintf("║  %-73s║\n", line))
		}
	}

	b.WriteString("║                                                                           ║\n")
	b.WriteString(fmt.Sprintf("║  More: help %-63s║\n", e.Topic))
	b.WriteString("╚═══════════════════════════════════════════════════════════════════════════╝\n")
	b.WriteString("\n")

	return b.String()
}

// wrapText wraps a string to fit within maxWidth characters per line.
func wrapText(s string, maxWidth int) []string {
	if len(s) <= maxWidth {
		return []string{s}
	}
	words := strings.Fields(s)
	var lines []string
	var current strings.Builder
	for _, word := range words {
		if current.Len() > 0 && current.Len()+1+len(word) > maxWidth {
			lines = append(lines, current.String())
			current.Reset()
		}
		if current.Len() > 0 {
			current.WriteByte(' ')
		}
		current.WriteString(word)
	}
	if current.Len() > 0 {
		lines = append(lines, current.String())
	}
	return lines
}
