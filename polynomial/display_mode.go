package polynomial

import (
	"fmt"
	"strings"
)

// AlgebraicLogDisplayMode controls how algebraic-log sums are rendered.
// It is display-only and does not alter IntegrationResult semantics.
type AlgebraicLogDisplayMode string

const (
	// AlgebraicLogDisplayExplicit keeps the existing pretty-printer behavior,
	// including explicit rewrites when supported.
	AlgebraicLogDisplayExplicit AlgebraicLogDisplayMode = "explicit"
	// AlgebraicLogDisplayCanonical prints Rothstein-Trager log sums in
	// canonical Σ_{z:P(z)=0} form where applicable.
	AlgebraicLogDisplayCanonical AlgebraicLogDisplayMode = "canonical"
	// AlgebraicLogDisplayBoth emits canonical and explicit renderings.
	AlgebraicLogDisplayBoth AlgebraicLogDisplayMode = "both"
)

// NormalizeAlgebraicLogDisplayMode returns a supported mode, defaulting to explicit.
func NormalizeAlgebraicLogDisplayMode(mode AlgebraicLogDisplayMode) AlgebraicLogDisplayMode {
	switch strings.ToLower(string(mode)) {
	case string(AlgebraicLogDisplayCanonical):
		return AlgebraicLogDisplayCanonical
	case string(AlgebraicLogDisplayBoth):
		return AlgebraicLogDisplayBoth
	case string(AlgebraicLogDisplayExplicit):
		fallthrough
	default:
		return AlgebraicLogDisplayExplicit
	}
}

// ParseAlgebraicLogDisplayMode parses user-facing mode strings.
func ParseAlgebraicLogDisplayMode(s string) (AlgebraicLogDisplayMode, error) {
	mode := NormalizeAlgebraicLogDisplayMode(AlgebraicLogDisplayMode(strings.TrimSpace(strings.ToLower(s))))
	if mode == AlgebraicLogDisplayExplicit && strings.TrimSpace(strings.ToLower(s)) != "" && strings.TrimSpace(strings.ToLower(s)) != string(AlgebraicLogDisplayExplicit) {
		return "", fmt.Errorf("invalid algebraic-log display mode %q (want: explicit, canonical, both)", s)
	}
	return mode, nil
}
