package polynomial

import (
	"fmt"
	"math"
	"sort"
	"strings"
)

func gcdInt(a, b int) int {
	if a < 0 {
		a = -a
	}
	if b < 0 {
		b = -b
	}
	for b != 0 {
		a, b = b, a%b
	}
	return a
}

func absInt(v int) int {
	if v == math.MinInt {
		return math.MaxInt
	}
	if v < 0 {
		return -v
	}
	return v
}

// FormatWithSubstitution takes a result string and replaces all instances of
// generated variable names (like t1, y1) with their human-readable forms
// (like log(x), sqrt(x)).
//
// This function applies substitutions iteratively to handle nested expressions:
// e.g., y1 -> sqrt(t1) -> sqrt(exp(x)) when t1 = exp(x).
func (fb *FieldBuilder) FormatWithSubstitution(result string) string {
	// Sort by variable name length descending to avoid partial replacements
	// e.g., replace "t10" before "t1"
	type varSub struct {
		varName string
		display string
	}
	var subs []varSub
	for varName, info := range fb.VarToExpr {
		var display string
		if info.Display != "" {
			// An atanh/acoth logarithm prints as 2*atanh(u) (builder_atanh_display_ry8rt.go).
			display = info.Display
		} else if info.FuncName == "pow" {
			// For rational powers, ArgStr is already the power expression like "x^(1/3)"
			display = info.ArgStr
		} else if info.FuncName == "const" {
			// Named constants (e.g., π/2) are displayed as-is.
			display = info.ArgStr
		} else {
			display = fmt.Sprintf("%s(%s)", info.FuncName, info.ArgStr)
		}
		subs = append(subs, varSub{varName, display})
	}
	// Sort by length descending to avoid partial replacements (e.g., "t10" before "t1")
	sort.Slice(subs, func(i, j int) bool {
		return len(subs[i].varName) > len(subs[j].varName)
	})
	// Apply substitutions iteratively until no more changes are made.
	// This handles nested substitutions like y1 -> sqrt(t1) -> sqrt(exp(x)).
	const maxIterations = 10 // Safety limit to prevent infinite loops
	for iter := 0; iter < maxIterations; iter++ {
		changed := false
		for _, sub := range subs {
			next := replaceTokenPowerAware(result, sub.varName, sub.display)
			if next != result {
				result = next
				changed = true
			}
		}
		if !changed {
			break
		}
	}
	return result
}

func replaceTokenPowerAware(s, token, repl string) string {
	if s == "" || token == "" {
		return s
	}
	var out strings.Builder
	for i := 0; i < len(s); {
		if strings.HasPrefix(s[i:], token) && isTokenBoundary(s, i-1) && isTokenBoundary(s, i+len(token)) {
			j := i + len(token)
			if j < len(s) && s[j] == '^' {
				out.WriteString("(")
				out.WriteString(repl)
				out.WriteString(")")
			} else {
				out.WriteString(repl)
			}
			i = j
			continue
		}
		out.WriteByte(s[i])
		i++
	}
	return out.String()
}

// GetVarSubstitutions returns the variable-to-expression mapping.
// This allows callers to perform their own substitutions.
func (fb *FieldBuilder) GetVarSubstitutions() map[string]ExtensionInfo {
	return fb.VarToExpr
}
