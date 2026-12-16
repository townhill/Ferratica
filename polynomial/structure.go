package polynomial

import (
	"errors"
	"fmt"
)

// ErrDependentExtension is the sentinel matched (errors.Is) by every *DependentExtensionError.
//
// A dependent extension is a REPRESENTATION decline, never a verdict about the integrand: by the
// Risch structure theorem (Bronstein Thm 9.3.1 / Cor 9.3.1, printed pp.283-285) the new log or exp
// is algebraic over the existing tower, so it must be expressed through the existing generators
// rather than adjoined. The builder rewrites the cases it can (exp_primitive_generator.go,
// tryRewriteExpWithStructure, reuseDependentExp); anything that still reaches
// ConstructElementaryExtension is reported with this typed error so callers can tell "not handled"
// apart from a proof of non-elementarity (Ferratica-wsbcb).
var ErrDependentExtension = errors.New("extension is algebraically dependent on the existing tower")

// DependentExtensionError reports a log or exp that the structure theorem shows is algebraic over
// the existing tower and that the builder could not rewrite. Its message is unchanged from the
// earlier untyped error so existing diagnostics still read the same.
type DependentExtensionError struct {
	Type     ExtensionType
	Operand  *RationalFunc
	Existing []string
	// ImaginaryAngle marks an exp dependent through 2i·(an arctangent, arccotangent or tangent angle)
	// with √−1 a constant (exp_imaginary_angle.go); errors.Is then also matches
	// errImaginaryAngleAlgebraicExp.
	ImaginaryAngle bool
}

func (e *DependentExtensionError) Error() string {
	if e.Type == ExtensionLog {
		return fmt.Sprintf("ln(%v) is algebraically dependent on existing extensions: %v", e.Operand, e.Existing)
	}
	existing := ""
	if len(e.Existing) > 0 {
		existing = e.Existing[0]
	}
	return fmt.Sprintf("exp(%v) is algebraically dependent on existing extension: %s", e.Operand, existing)
}

// Is makes errors.Is(err, ErrDependentExtension) hold for every DependentExtensionError.
func (e *DependentExtensionError) Is(target error) bool {
	return target == ErrDependentExtension || (e.ImaginaryAngle && target == errImaginaryAngleAlgebraicExp)
}

// ConstructElementaryExtension attempts to extend the field with a new elementary function.
// It validates the Risch Structure Theorems to ensure algebraic independence.
//
// type: ExtensionLog or ExtensionExp
// operand: f in ln(f) or exp(f)
// newVar: the name for the new variable t
func (df *DifferentialField) ConstructElementaryExtension(extType ExtensionType, operand *RationalFunc, newVar string) error {
	if df.Contains(newVar) {
		return fmt.Errorf("variable %s already exists in the field", newVar)
	}

	// Calculate D(f)
	Df := df.DerivOp.DerivRationalFunc(operand)

	var Dt *RationalFunc

	switch extType {
	case ExtensionLog:
		// t = ln(f)
		// D(t) = D(f) / f
		if operand.IsZero() {
			return fmt.Errorf("cannot take log of zero")
		}

		// Structure Theorem for Logarithms:
		// Check if ln(f) is algebraically dependent on existing extensions
		deps, err := CheckLogDependency(operand, df)
		if err != nil {
			return fmt.Errorf("ConstructElementaryExtension: log dependency check failed: %w", err)
		}
		if deps != nil && len(deps) > 0 {
			// This extension is dependent on existing extensions
			// Return an error indicating the dependency
			var depNames []string
			for _, dep := range deps {
				depNames = append(depNames, dep.Var)
			}
			return &DependentExtensionError{Type: ExtensionLog, Operand: operand, Existing: depNames}
		}

		// Additional check: if D(f)/f has an elementary integral in the subfield,
		// then ln(f) is not independent. This requires recursive integration.
		// For now, we'll proceed with the extension after the dependency check above

		// D(t) = D(f) / f
		Dt = Df.Div(operand)
		recordTowerLogMonomial(df, newVar, operand)

	case ExtensionExp:
		// t = exp(f)
		// D(t) = D(f) * t

		// Structure Theorem for Exponentials:
		// Check if exp(f) is algebraically dependent on existing extensions
		dep, err := CheckExpDependency(operand, df)
		if err != nil {
			return fmt.Errorf("ConstructElementaryExtension: exp dependency check failed: %w", err)
		}
		if dep != nil {
			// This extension is dependent on an existing extension
			// Return an error indicating the dependency
			imaginaryAngle := isImaginaryAngleExtension(dep.Type)
			return &DependentExtensionError{Type: ExtensionExp, Operand: operand, Existing: []string{dep.Var}, ImaginaryAngle: imaginaryAngle}
		}

		// Additional check: if f = Σ cᵢ·ln(gᵢ) + h, then exp(f) is algebraic
		// This requires checking if D(f) can be expressed as a log derivative combination
		// For now, we'll proceed with the extension

		// D(t) = D(f) * t
		// We need to represent 't' as a RationalFunc.
		// But 't' is not yet in the field.
		// However, D(t) will be an element of K(t).
		// Our DiffOperator stores D(t) as a RationalFunc.
		// This RationalFunc must be valid in the NEW field K(t).
		// The current RationalFunc implementation allows arbitrary variables.
		// So we can construct 't' as a polynomial.

		tPoly := NewPolyVar(newVar)
		tRat := NewRationalFunc(tPoly, polyOne)
		Dt = Df.Mul(tRat)
		recordTowerExpMonomial(df, newVar, operand)

	default:
		return fmt.Errorf("unsupported extension type")
	}

	// Add to extensions
	ext := &Extension{
		Var:     newVar,
		Type:    extType,
		Operand: operand,
		Deriv:   Dt,
	}
	df.Extensions = append(df.Extensions, ext)

	// Update DiffOperator
	df.DerivOp.VarDeriv[newVar] = Dt

	return nil
}
