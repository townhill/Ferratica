package cmd

import (
	"strings"
	"testing"
	"ferratica/polynomial"
)

func TestHelpExamples(t *testing.T) {
	for name, entry := range replCommandHelpRegistry {
		if entry.Example == "" {
			continue
		}
		
		input := strings.TrimSpace(entry.Example)
		
		// Skip known problematic things like assumes, info requests
		if input == "assumptions()" || input == "clear_assumptions()" || 
			strings.HasPrefix(input, "assume(") {
			continue
		}
		
		// Try standalone command first
		out, matched, err := executeStandaloneCommandRepl(input, polynomial.OutputSyntaxText, 5)
		if matched {
			if err != nil {
				t.Errorf("Command %s (standalone) failed: %v\nExample: %s\nOutput: %s", name, err, input, out)
			}
			continue
		}
		
		// If not a standalone command, try standard evaluation
		out, err = renderStandaloneExprRepl(input, polynomial.OutputSyntaxText)
		if err != nil {
			t.Errorf("Command %s (AST eval) failed: %v\nExample: %s\nOutput: %s", name, err, input, out)
		}
	}
}
