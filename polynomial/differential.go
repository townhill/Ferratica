// Package polynomial provides the Module of Differentials Ω_{K/C} from Bronstein Section 9.1.
//
// The module of differentials is a fundamental algebraic structure for understanding
// derivations. Elements are formal sums Σ aᵢ d(vᵢ) where aᵢ are rational functions
// and vᵢ are variables (base variable or extension variables).
//
// Key properties:
//   - d(a + b) = da + db  (additivity)
//   - d(ab) = a·db + b·da  (Leibniz rule)
//   - d(c) = 0 for constants c  (C-linearity)
//
// Universal Property (Lemma 9.1.1): For any C-derivation D: K → M, there exists
// a unique K-linear map D̂: Ω → M such that D = D̂ ∘ d.

package polynomial

import (
	"sort"
	"strings"
)

// Differential represents an element of the module of differentials Ω_{K/C}.
// Elements are formal sums Σ aᵢ d(vᵢ) where:
//   - aᵢ ∈ K (rational functions)
//   - vᵢ are variables (base variable or extension symbols)
//
// The representation is sparse: only non-zero terms are stored.
type Differential struct {
	Terms []DifferentialTerm
}

// DifferentialTerm represents a single term aᵢ d(vᵢ) in a differential.
type DifferentialTerm struct {
	Coeff    *RationalFunc // The coefficient aᵢ ∈ K
	Variable string        // The variable vᵢ (e.g., "x", "t1", "t2")
}

// DifferentialZero returns the zero element of Ω.
func DifferentialZero() *Differential {
	return &Differential{Terms: nil}
}

// NewDifferential creates a differential from a single term a·d(v).
func NewDifferential(coeff *RationalFunc, variable string) *Differential {
	if coeff == nil || coeff.IsZero() {
		return DifferentialZero()
	}
	return &Differential{
		Terms: []DifferentialTerm{{Coeff: coeff, Variable: variable}},
	}
}

// IsZero returns true if this differential is zero in Ω.
func (d *Differential) IsZero() bool {
	if d == nil || len(d.Terms) == 0 {
		return true
	}
	for _, term := range d.Terms {
		if term.Coeff != nil && !term.Coeff.IsZero() {
			return false
		}
	}
	return true
}

// Add returns the sum of two differentials: d + other.
func (d *Differential) Add(other *Differential) *Differential {
	if d.IsZero() {
		if other == nil {
			return DifferentialZero()
		}
		return other.Copy()
	}
	if other.IsZero() {
		return d.Copy()
	}

	// Combine all terms and simplify
	result := &Differential{
		Terms: make([]DifferentialTerm, 0, len(d.Terms)+len(other.Terms)),
	}
	result.Terms = append(result.Terms, d.Terms...)
	result.Terms = append(result.Terms, other.Terms...)

	return result.Simplify()
}

// Sub returns the difference of two differentials: d - other.
func (d *Differential) Sub(other *Differential) *Differential {
	if other.IsZero() {
		return d.Copy()
	}
	return d.Add(other.Neg())
}

// Neg returns the negation of this differential.
func (d *Differential) Neg() *Differential {
	if d.IsZero() {
		return DifferentialZero()
	}
	result := &Differential{
		Terms: make([]DifferentialTerm, len(d.Terms)),
	}
	for i, term := range d.Terms {
		result.Terms[i] = DifferentialTerm{
			Coeff:    term.Coeff.Neg(),
			Variable: term.Variable,
		}
	}
	return result
}

// Mul multiplies a differential by a scalar (R-module structure): scalar · d.
// This implements the K-module structure on Ω.
func (d *Differential) Mul(scalar *RationalFunc) *Differential {
	if d.IsZero() || scalar == nil || scalar.IsZero() {
		return DifferentialZero()
	}
	result := &Differential{
		Terms: make([]DifferentialTerm, len(d.Terms)),
	}
	for i, term := range d.Terms {
		result.Terms[i] = DifferentialTerm{
			Coeff:    term.Coeff.Mul(scalar),
			Variable: term.Variable,
		}
	}
	return result.Simplify()
}

// Copy returns a deep copy of this differential.
func (d *Differential) Copy() *Differential {
	if d == nil {
		return DifferentialZero()
	}
	result := &Differential{
		Terms: make([]DifferentialTerm, len(d.Terms)),
	}
	copy(result.Terms, d.Terms)
	return result
}

// Simplify combines like terms (terms with the same variable).
// Returns a new canonical differential with sorted, simplified terms.
func (d *Differential) Simplify() *Differential {
	if d.IsZero() {
		return DifferentialZero()
	}

	// Group coefficients by variable
	coeffsByVar := make(map[string]*RationalFunc)
	for _, term := range d.Terms {
		if term.Coeff == nil || term.Coeff.IsZero() {
			continue
		}
		if existing, ok := coeffsByVar[term.Variable]; ok {
			coeffsByVar[term.Variable] = existing.Add(term.Coeff)
		} else {
			coeffsByVar[term.Variable] = term.Coeff
		}
	}

	// Build result with non-zero terms, sorted by variable
	var vars []string
	for v := range coeffsByVar {
		vars = append(vars, v)
	}
	sort.Strings(vars)

	result := &Differential{Terms: make([]DifferentialTerm, 0, len(vars))}
	for _, v := range vars {
		coeff := coeffsByVar[v].Simplify()
		if !coeff.IsZero() {
			result.Terms = append(result.Terms, DifferentialTerm{
				Coeff:    coeff,
				Variable: v,
			})
		}
	}

	return result
}

// Apply evaluates this differential using a derivation operator.
// This implements the universal property: given D, compute D̂(ω) where D = D̂ ∘ d.
//
// For ω = Σ aᵢ d(vᵢ), we have D̂(ω) = Σ aᵢ · D(vᵢ).
func (d *Differential) Apply(op *DiffOperator) *RationalFunc {
	if d.IsZero() || op == nil {
		return rationalZero
	}

	result := rationalZero
	for _, term := range d.Terms {
		if term.Coeff == nil || term.Coeff.IsZero() {
			continue
		}
		// Get D(variable) from the derivation
		var Dv *RationalFunc
		if varDeriv, ok := op.VarDeriv[term.Variable]; ok {
			Dv = varDeriv
		} else {
			// For base variable or unknown, D(v) = 1 (assuming d/dv derivative)
			Dv = rationalOne
		}
		result = result.Add(term.Coeff.Mul(Dv))
	}
	return result.Simplify()
}

// String returns a human-readable representation of this differential.
// Example: "(2*x) d(x) + (1/x) d(t1)"
func (d *Differential) String() string {
	if d.IsZero() {
		return "0"
	}

	var parts []string
	for _, term := range d.Terms {
		coeffStr := term.Coeff.String()
		// Simplify coefficient display
		if coeffStr == "1" {
			parts = append(parts, "d("+term.Variable+")")
		} else if coeffStr == "-1" {
			parts = append(parts, "-d("+term.Variable+")")
		} else {
			parts = append(parts, "("+coeffStr+") d("+term.Variable+")")
		}
	}

	return strings.Join(parts, " + ")
}

// Equals checks if two differentials are equal (after simplification).
func (d *Differential) Equals(other *Differential) bool {
	d1 := d.Simplify()
	d2 := other.Simplify()

	if len(d1.Terms) != len(d2.Terms) {
		return false
	}

	for i := range d1.Terms {
		if d1.Terms[i].Variable != d2.Terms[i].Variable {
			return false
		}
		if !d1.Terms[i].Coeff.Sub(d2.Terms[i].Coeff).IsZero() {
			return false
		}
	}
	return true
}
