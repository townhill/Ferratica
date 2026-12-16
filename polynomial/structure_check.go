package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"sort"
)

const maxIntegrationConstantDepth = 3

func ratIntegerInRange(n *big.Rat, min, max int64) (int64, bool) {
	if n == nil || !n.IsInt() {
		return 0, false
	}
	num := n.Num()
	if num == nil || !num.IsInt64() {
		return 0, false
	}
	v := num.Int64()
	if v < min || v > max {
		return 0, false
	}
	return v, true
}

func ratInt64Exact(n *big.Rat) (num, den int64, ok bool) {
	if n == nil {
		return 0, 0, false
	}
	nNum, nDen := n.Num(), n.Denom()
	if nNum == nil || nDen == nil || !nNum.IsInt64() || !nDen.IsInt64() {
		return 0, 0, false
	}
	return nNum.Int64(), nDen.Int64(), true
}

// verifyConstantByIntegration checks if r differs from a constant by attempting
// to verify that D(r) integrates to a constant.
func verifyConstantByIntegration(r *RationalFunc, D *DiffOperator, field *DifferentialField) (bool, error) {
	if r == nil {
		return false, fmt.Errorf("verifyConstantByIntegration: input cannot be nil")
	}
	if D == nil || field == nil {
		return false, fmt.Errorf("verifyConstantByIntegration: derivation and field must be provided")
	}
	deriv := D.DerivRationalFunc(r)
	if deriv == nil {
		return false, fmt.Errorf("verifyConstantByIntegration: derivative evaluation failed")
	}
	deriv = deriv.Simplify()
	if IsZeroInField(deriv, field) {
		return true, nil
	}
	_, isConst, err := integrateForConstantCheck(deriv, D, field, 0)
	if err != nil {
		return false, err
	}
	return isConst, nil
}

// verifyDerivativeByIntegration checks if r is an exact derivative in the current field.
func verifyDerivativeByIntegration(r *RationalFunc, D *DiffOperator, field *DifferentialField) (bool, error) {
	if r == nil {
		return false, fmt.Errorf("verifyDerivativeByIntegration: input cannot be nil")
	}
	if D == nil || field == nil {
		return false, fmt.Errorf("verifyDerivativeByIntegration: derivation and field must be provided")
	}
	if r.IsZero() {
		return true, nil
	}
	fieldVar := field.BaseVar
	if fieldVar == "" {
		fieldVar = findBaseVar(D)
	}
	h, ok, err := RischDEGeneralFromRF(rationalZero, r, D, field, fieldVar)
	if err != nil && errors.Is(err, ErrRischDEUndecided) {
		// Not decided (Ferratica-rjcsr.3): r is not SHOWN to be a derivative, which is what
		// "false" reports here; no dependency is claimed without a verified h.
		return false, nil
	}
	if err != nil || !ok || h == nil {
		return false, err
	}
	dh := D.DerivRationalFunc(h)
	if dh == nil {
		return false, fmt.Errorf("verifyDerivativeByIntegration: derivative evaluation failed")
	}
	if IsZeroInField(dh.Sub(r).Simplify(), field) {
		return true, nil
	}
	return false, nil
}

// integrateForConstantCheck performs a limited integration to check
// if a rational function integrates to a constant.
func integrateForConstantCheck(f *RationalFunc, D *DiffOperator, field *DifferentialField, depth int) (*RationalFunc, bool, error) {
	if f == nil {
		return nil, false, fmt.Errorf("integrateForConstantCheck: integrand cannot be nil")
	}
	if D == nil || field == nil {
		return nil, false, fmt.Errorf("integrateForConstantCheck: derivation and field must be provided")
	}
	if depth > maxIntegrationConstantDepth {
		return nil, false, nil
	}
	if f.IsZero() {
		return rationalZero, true, nil
	}
	topVar := field.GetTopVariable()
	fNum := convertPolyMVToPolyOverField(f.Num, topVar)
	fDen := convertPolyMVToPolyOverField(f.Den, topVar)
	result, err := Integrate(fNum, fDen, field)
	if err != nil {
		return nil, false, nil
	}
	if result == nil {
		return nil, false, nil
	}
	if result.NonElementaryPart != nil && !result.NonElementaryPart.IsZero() {
		return nil, false, nil
	}
	if len(result.LogParts) > 0 || len(result.ExpLogParts) > 0 || len(result.RealLogParts) > 0 || len(result.ArctanParts) > 0 {
		return nil, false, nil
	}
	if result.RationalPartNum == nil || result.RationalPartDen == nil {
		return nil, false, nil
	}
	antideriv, err := polyOverFieldFracToRationalFuncMultivariate(result.RationalPartNum, result.RationalPartDen)
	if err != nil || antideriv == nil {
		return nil, false, nil
	}
	if !IsConstantInField(antideriv, field) {
		return antideriv, false, nil
	}
	residual := D.DerivRationalFunc(antideriv).Simplify().Sub(f).Simplify()
	if IsZeroInField(residual, field) {
		return antideriv, true, nil
	}
	if depth+1 <= maxIntegrationConstantDepth {
		return integrateForConstantCheck(residual, D, field, depth+1)
	}
	return antideriv, false, nil
}

// CheckExpDependency checks if a new exponential extension exp(f) is algebraically
// dependent on existing extensions in the field.
//
// According to the Risch Structure Theorem for exponentials:
// - exp(f) is algebraic over K iff f = Σ cᵢ·ln(gᵢ) + h where h ∈ K
// - If f = n·ln(g) for integer n, then exp(f) = g^n (already in field)
// - If f = f₁ + f₂ where f₁ is constant, then exp(f) = exp(f₁)·exp(f₂)
//
// Returns:
//   - existingExt: The existing extension that makes this one redundant, or nil
//   - error: If dependency check fails
func CheckExpDependency(f *RationalFunc, field *DifferentialField) (*Extension, error) {
	if f == nil {
		return nil, fmt.Errorf("CheckExpDependency: f cannot be nil")
	}
	if field == nil {
		return nil, fmt.Errorf("CheckExpDependency: field cannot be nil")
	}

	// Strategy 1: Check if f = n·ln(g) for some existing log extension g
	// This means exp(f) = exp(n·ln(g)) = g^n
	// However, we need to be careful: if f is itself a variable representing a log,
	// we should check if f = ln(g) directly
	for _, ext := range field.Extensions {
		if ext.Type == ExtensionLog {
			// Check if f is the variable of this log extension
			// If f represents the same variable as ext.Var, then exp(f) = exp(ln(ext.Operand)) = ext.Operand
			// This is a dependency, but we'll allow it for now (as the test expects)
			// A more sophisticated check would verify that f actually equals ln(ext.Operand)

			// Check if f = n·ln(g) where g = ext.Operand
			// We need to check if D(f) = n·D(g)/g
			Df := field.DerivOp.DerivRationalFunc(f)
			Dg := field.DerivOp.DerivRationalFunc(ext.Operand)
			DgOverG := Dg.Div(ext.Operand)

			// Skip if DgOverG is zero (constant operand) to avoid division by zero
			if DgOverG.IsZero() {
				continue
			}

			// Check if D(f) / (D(g)/g) is a constant integer
			ratio := Df.Div(DgOverG)
			if IsConstantWithDerivation(ratio, field.DerivOp) {
				if n, ok := rationalFuncAsRat(ratio); ok && n.IsInt() && n.Sign() != 0 {
					// f = n·ln(g) + constant, so exp(f) = constant·g^n
					// This means exp(f) is algebraically dependent on g for any nonzero integer n.
					return ext, nil
				}
			}
		}
	}

	// Strategy 2: Check if f = f₁ + f₂ where f₁ is constant
	// Factor out constant part: exp(f₁ + f₂) = exp(f₁)·exp(f₂)
	// For now, we'll handle this in normalization

	// Strategy 3: Full structure-theorem check using constant-coefficient linear algebra on derivatives.
	// We try to express D(f) as a Q-linear combination of derivative terms coming from existing
	// log-extension variables and operands of existing exponential extensions.
	dep, err := checkExpDependencyStrategy3(f, field)
	if err != nil {
		return nil, err
	}
	if dep != nil {
		return dep, nil
	}

	return nil, nil // No dependency found
}

// CheckLogDependency checks if a new logarithmic extension ln(f) is algebraically
// dependent on existing extensions in the field.
//
// According to the Risch Structure Theorem for logarithms:
//   - ln(f) is algebraic over K iff D(f)/f = D(g)/g + c for some g ∈ K, c ∈ Const(K)
//   - If f = g₁^c₁ · ... · gₙ^cₙ where gᵢ are existing extensions, then
//     ln(f) = c₁·ln(g₁) + ... + cₙ·ln(gₙ) (combination of existing logs)
//
// Returns:
//   - existingExts: List of existing extensions that make this one redundant, or nil
//   - error: If dependency check fails
func CheckLogDependency(f *RationalFunc, field *DifferentialField) ([]*Extension, error) {
	if f == nil {
		return nil, fmt.Errorf("CheckLogDependency: f cannot be nil")
	}
	if field == nil {
		return nil, fmt.Errorf("CheckLogDependency: field cannot be nil")
	}

	// Strategy 1: Check if f = g^n for some existing extension g
	// This means ln(f) = n·ln(g)
	for _, ext := range field.Extensions {
		if ext.Type == ExtensionLog {
			// Check if f = g^n where g = ext.Operand
			// We need to check if D(f)/f = n·D(g)/g
			Df := field.DerivOp.DerivRationalFunc(f)
			Dg := field.DerivOp.DerivRationalFunc(ext.Operand)
			DfOverF := Df.Div(f)
			DgOverG := Dg.Div(ext.Operand)
			if DgOverG == nil || DgOverG.IsZero() {
				// Skip constants: if D(g)/g = 0 then this strategy can't infer an exponent.
				continue
			}

			// Check if (D(f)/f) / (D(g)/g) is a constant integer
			ratio := DfOverF.Div(DgOverG)
			if IsConstantWithDerivation(ratio, field.DerivOp) {
				if n, ok := rationalFuncAsRat(ratio); ok && n.IsInt() && n.Sign() != 0 {
					// f = constant·g^n, so ln(f) = constant + n·ln(g)
					// Dependency holds for any nonzero integer n.
					return []*Extension{ext}, nil
				}
			}
		}
	}

	// Strategy 2: Check if f is a product of existing extensions raised to powers
	// f = g₁^c₁ · ... · gₙ^cₙ
	// This requires checking if D(f)/f = Σ cᵢ·D(gᵢ)/gᵢ
	//
	// The full Risch Structure Theorem requires solving a linear system:
	// D(f)/f = c₁·D(g₁)/g₁ + c₂·D(g₂)/g₂ + ... + cₙ·D(gₙ)/gₙ + D(h)
	// where cᵢ are constants and h is in the base field.
	//
	// For 95% completeness, we use a heuristic that checks if D(f)/f can be
	// expressed as a linear combination. We check each existing log extension
	// and accumulate matches.
	Df := field.DerivOp.DerivRationalFunc(f)
	DfOverF := Df.Div(f)

	// Collect all log derivative terms: D(gᵢ)/gᵢ for each log extension
	type logDerivTerm struct {
		ext  *Extension
		term *RationalFunc // D(g)/g
	}
	var logTerms []logDerivTerm
	for _, ext := range field.Extensions {
		if ext.Type == ExtensionLog {
			Dg := field.DerivOp.DerivRationalFunc(ext.Operand)
			DgOverG := Dg.Div(ext.Operand)
			if !DgOverG.IsZero() {
				logTerms = append(logTerms, logDerivTerm{ext: ext, term: DgOverG})
			}
		}
	}

	if len(logTerms) > 0 {
		// Heuristic: Try to express D(f)/f as a linear combination of existing log-derivatives.
		// We check if D(f)/f matches any single term (common case: ln(x²) = 2·ln(x))
		// or if it can be written as a sum of terms.
		var matchingExts []*Extension
		remaining := DfOverF

		// First pass: Check for exact matches (single term)
		for _, lt := range logTerms {
			if remaining.IsZero() {
				break
			}
			// Check if remaining / lt.term is a nonzero integer constant.
			if !lt.term.IsZero() {
				ratio := remaining.Div(lt.term)
				if IsConstantWithDerivation(ratio, field.DerivOp) {
					if c, ok := rationalFuncAsRat(ratio); ok && c.IsInt() && c.Sign() != 0 {
						matchingExts = append(matchingExts, lt.ext)
						// Subtract this term: remaining = remaining - c·lt.term
						scaledTerm := lt.term.Mul(NewRationalConst(c))
						remaining = remaining.Sub(scaledTerm)
					}
				}
			}
		}

		// If we've matched all terms and remaining is a derivative (D(h) for h in base field),
		// then we have a full linear combination.
		if len(matchingExts) > 0 {
			isDeriv, err := verifyDerivativeByIntegration(remaining, field.DerivOp, field)
			if err != nil {
				return nil, err
			}
			if isDeriv {
				return matchingExts, nil
			}
		}
	}

	// Strategy 3: Full structure-theorem check using constant-coefficient linear algebra on D(f)/f.
	// This can detect dependencies involving existing exponentials (e.g. ln(exp(x)) = x).
	deps, err := checkLogDependencyStrategy3(f, field)
	if err != nil {
		return nil, err
	}
	if deps != nil {
		return deps, nil
	}

	return nil, nil // No dependency found
}

type structureTheoremBasisTerm struct {
	ext       *Extension
	primitive *RationalFunc
	deriv     *RationalFunc
	// expValue is exp(primitive) as an element of K, set only by expStructureBasis.
	expValue *RationalFunc
	// expValueInv is 1/expValue written without a denominator in √−1, set when expStructureBasis
	// knows one (the inverse sines: (i*u + y)*(y - i*u) = y^2 + u^2 = 1). Negative powers use it.
	expValueInv *RationalFunc
	// imaginaryAngle marks an arctangent or tangent entering (9.9) through 2i·(its angle), which
	// expStructureBasis adds when √−1 is a constant (exp_imaginary_angle.go).
	imaginaryAngle bool
}

func buildStructureTheoremBasis(field *DifferentialField) []structureTheoremBasisTerm {
	if field == nil {
		return nil
	}
	var terms []structureTheoremBasisTerm
	for _, ext := range field.Extensions {
		if ext == nil {
			continue
		}
		switch ext.Type {
		case ExtensionLog:
			// primitive: t = ln(g) (the extension variable itself)
			tVar := NewRationalFunc(NewPolyVar(ext.Var), polyOne)
			deriv := ext.Deriv
			if deriv == nil || deriv.IsZero() {
				if field.DerivOp != nil && field.DerivOp.VarDeriv != nil {
					deriv = field.DerivOp.VarDeriv[ext.Var]
				}
			}
			if deriv == nil || deriv.IsZero() {
				continue
			}
			terms = append(terms, structureTheoremBasisTerm{
				ext:       ext,
				primitive: tVar,
				deriv:     deriv,
			})

		case ExtensionExp:
			// primitive: operand u where ext.Var = exp(u); then D(u) = D(ext.Var)/ext.Var
			if ext.Operand == nil {
				continue
			}
			if field.DerivOp == nil {
				continue
			}
			du := field.DerivOp.DerivRationalFunc(ext.Operand)
			if du == nil || du.IsZero() {
				continue
			}
			terms = append(terms, structureTheoremBasisTerm{
				ext:       ext,
				primitive: ext.Operand,
				deriv:     du,
			})

		case ExtensionTan:
			// For tan(a), the primitive is the operand a itself.
			// D(a) = D(t)/(1+t²) where t = tan(a).
			if ext.Operand == nil || field.DerivOp == nil {
				continue
			}
			da := field.DerivOp.DerivRationalFunc(ext.Operand)
			if da == nil || da.IsZero() {
				continue
			}
			terms = append(terms, structureTheoremBasisTerm{
				ext:       ext,
				primitive: ext.Operand,
				deriv:     da,
			})

		case ExtensionArctan:
			// For arctan(f), the extension variable t itself is the primitive.
			// D(t) = D(f)/(1+f²).
			tVar := NewRationalFunc(NewPolyVar(ext.Var), polyOne)
			deriv := ext.Deriv
			if deriv == nil || deriv.IsZero() {
				if field.DerivOp != nil && field.DerivOp.VarDeriv != nil {
					deriv = field.DerivOp.VarDeriv[ext.Var]
				}
			}
			if deriv == nil || deriv.IsZero() {
				continue
			}
			terms = append(terms, structureTheoremBasisTerm{
				ext:       ext,
				primitive: tVar,
				deriv:     deriv,
			})

		case ExtensionPrimitive, ExtensionErf, ExtensionEi, ExtensionLi, ExtensionSi, ExtensionCi, ExtensionLi2, ExtensionTi2, ExtensionClausen2, ExtensionEllipticF, ExtensionEllipticE,
			ExtensionFresnelS, ExtensionFresnelC, ExtensionGammaInc, ExtensionDigamma, ExtensionPolyGamma, ExtensionIncompleteBeta:
			// For general primitive t (e.g., Ei, li, erf), the extension variable itself
			// is the primitive. D(t) is stored in ext.Deriv.
			// Per Rothstein-Caviness Theorem 9.4.1, these contribute to the basis.
			tVar := NewRationalFunc(NewPolyVar(ext.Var), polyOne)
			deriv := ext.Deriv
			if deriv == nil || deriv.IsZero() {
				if field.DerivOp != nil && field.DerivOp.VarDeriv != nil {
					deriv = field.DerivOp.VarDeriv[ext.Var]
				}
			}
			if deriv == nil || deriv.IsZero() {
				continue
			}
			terms = append(terms, structureTheoremBasisTerm{
				ext:       ext,
				primitive: tVar,
				deriv:     deriv,
			})
		}
	}
	return terms
}

func algebraicDependencySentinel() *Extension {
	return &Extension{Var: "<algebraic dependency>", Type: ExtensionBase}
}

// checkExpDependencyStrategy3 implements the structure theorem check for exponentials:
// exp(f) is algebraically dependent over K if f differs by a constant from a Q-linear
// combination of existing logarithmic monomials and exponential operands.
//
// At the derivative level this is:
//
//	D(f) = Σ a_i * D(t_i) + Σ b_j * D(u_j)
//
// where t_i are existing log-extension variables (t_i = ln(g_i)) and u_j are operands
// of existing exponential extensions (exp(u_j) already in K), with a_i, b_j ∈ Q. When √−1 is a
// constant, arctangents enter as the logarithms 2i·t and tangents tan(a) as the exponentials of
// 2i·a (Bronstein Lemma 9.3.3 cases 1c-1d; expStructureBasis, Ferratica-j41ys).
func checkExpDependencyStrategy3(f *RationalFunc, field *DifferentialField) (*Extension, error) {
	if f == nil || field == nil || field.DerivOp == nil {
		return nil, nil
	}

	Df := field.DerivOp.DerivRationalFunc(f)
	if Df == nil {
		return nil, nil
	}
	Df = Df.Simplify()

	// If D(f)=0 then f is constant w.r.t. the derivation and exp(f) is a (new) constant.
	if Df.IsZero() {
		return algebraicDependencySentinel(), nil
	}

	terms := expStructureBasis(field)
	if len(terms) == 0 {
		return nil, nil
	}

	coeffs, ok, err := solveExpStructureSystem(Df, terms, field)
	if err != nil || !ok {
		return nil, err
	}

	// Pick a witness extension (solveExpStructureSystem verified the combination exactly). An
	// imaginary-angle term is preferred, so that ConstructElementaryExtension can mark the decline
	// (DependentExtensionError.ImaginaryAngle).
	var witness *Extension
	for i, c := range coeffs {
		if c == nil || c.IsZero() {
			continue
		}
		if witness == nil || (terms[i].imaginaryAngle && !isImaginaryAngleExtension(witness.Type)) {
			witness = terms[i].ext
		}
	}
	if witness == nil {
		return algebraicDependencySentinel(), nil
	}

	// Check that f differs from the reconstructed combination by a constant.
	recon := rationalZero
	for i, c := range coeffs {
		if c == nil || c.IsZero() {
			continue
		}
		recon = recon.Add(terms[i].primitive.Mul(c))
	}
	diff := f.Sub(recon).Simplify()
	isConst, err := verifyConstantByIntegration(diff, field.DerivOp, field)
	if err == nil && isConst {
		return witness, nil
	}

	return nil, nil
}

// checkLogDependencyStrategy3 implements the structure theorem check for logarithms:
// ln(f) is algebraically dependent over K if f is, up to a constant multiple, in the
// multiplicative group generated by existing log operands and exponential extensions.
//
// At the derivative level this is:
//
//	D(f)/f = Σ a_i * D(t_i) + Σ b_j * D(u_j)
//
// with a_i, b_j ∈ Const(K) and the same basis terms as in checkExpDependencyStrategy3.
func checkLogDependencyStrategy3(f *RationalFunc, field *DifferentialField) ([]*Extension, error) {
	if f == nil || field == nil || field.DerivOp == nil {
		return nil, nil
	}
	if f.IsZero() {
		return []*Extension{algebraicDependencySentinel()}, nil
	}

	Df := field.DerivOp.DerivRationalFunc(f)
	DfOverF := Df.Div(f).Simplify()
	if DfOverF.IsZero() {
		// D(f)/f = 0 means f is a constant.
		// ln(constant) is a NEW constant, not dependent on existing extensions.
		// We should allow this extension, not flag it as dependent.
		return nil, nil
	}

	terms := buildStructureTheoremBasis(field)
	if len(terms) == 0 {
		return nil, nil
	}
	derivs := make([]*RationalFunc, len(terms))
	for i, term := range terms {
		derivs[i] = term.deriv
	}

	coeffs, ok, err := solveConstantLinearCombinationRF(DfOverF, derivs, field.DerivOp, field)
	if err != nil || !ok {
		return nil, err
	}

	sum := rationalZero
	for i, c := range coeffs {
		if c == nil || c.IsZero() {
			continue
		}
		sum = sum.Add(derivs[i].Mul(c))
	}
	remainder := DfOverF.Sub(sum).Simplify()
	isDeriv, err := verifyDerivativeByIntegration(remainder, field.DerivOp, field)
	if err != nil || !isDeriv {
		return nil, nil
	}

	// Report which existing extensions contribute (or a sentinel if only a constant factor is involved).
	var deps []*Extension
	seen := make(map[string]struct{})
	for i, c := range coeffs {
		if c == nil || c.IsZero() {
			continue
		}
		ext := terms[i].ext
		if ext == nil {
			continue
		}
		if _, ok := seen[ext.Var]; ok {
			continue
		}
		seen[ext.Var] = struct{}{}
		deps = append(deps, ext)
	}
	if len(deps) == 0 {
		return []*Extension{algebraicDependencySentinel()}, nil
	}
	return deps, nil
}

// CheckTanDependency reports whether tan(f) is algebraic over the field by the tangent structure
// theorem (Bronstein Theorem 9.3.2(ii), Corollary 9.3.2(iv), printed pp.288-292): it returns an
// existing tangent/arctangent extension occurring in the dependency f = Σ r_i θ_i + c, or nil when
// tan(f) is a monomial. tan of a constant returns nil (it is a constant, see AddTanExtension).
// The full decision and the rewrite live in tangent_structure.go (Ferratica-0y53q.2).
func CheckTanDependency(f *RationalFunc, field *DifferentialField) (*Extension, error) {
	if f == nil || field == nil || field.DerivOp == nil {
		return nil, nil
	}
	Df := field.DerivOp.DerivRationalFunc(f)
	if Df == nil || IsZeroInField(Df.Simplify(), field) {
		return nil, nil
	}
	dep, _, err := analyzeTanStructure(f, field)
	if err != nil {
		return nil, err
	}
	if dep == nil || len(dep.terms) == 0 {
		return nil, nil
	}
	return dep.terms[0].ext, nil
}

// ComputeTanMultipleAngle returns tan(n*a) as a rational function of t = tan(a) for an integer n
// (de Moivre: with (1 + i t)^n = R + i I, tan(n a) = I/R). It returns nil for a non-integer n
// (tan(a/q) is algebraic of degree q over Q(tan a)) and for |n| beyond the multiple-angle bound.
func ComputeTanMultipleAngle(n *big.Rat, tanVar string) *RationalFunc {
	if n == nil || !n.IsInt() || !n.Num().IsInt64() {
		return nil
	}
	r, err := tanMultipleAngleRational(n.Num().Int64(), tanVar)
	if err != nil {
		return nil
	}
	return r
}

// CheckArctanDependency checks if arctan(f) is algebraically dependent on existing extensions.
//
// According to the Real Risch Structure Theorem (Theorem 9.3.2):
// arctan(f) is algebraic over K iff D(f)/(1+f²) = Σ cᵢ·Dtᵢ for existing arctan/tan primitives.
//
// Returns:
//   - existingExts: List of existing extensions making this redundant, or nil
//   - error: If dependency check fails
func CheckArctanDependency(f *RationalFunc, field *DifferentialField) ([]*Extension, error) {
	if f == nil || field == nil || field.DerivOp == nil {
		return nil, nil
	}

	// Compute D(f)/(1+f²)
	Df := field.DerivOp.DerivRationalFunc(f)
	if Df == nil {
		return nil, nil
	}
	fSquared := f.Mul(f)
	onePlusFSq := rationalOne.Add(fSquared)
	DfOverOnePlusFSq := Df.Div(onePlusFSq).Simplify()

	if DfOverOnePlusFSq.IsZero() {
		// D(f)/(1+f²) = 0 means f is constant; arctan(constant) is a new constant.
		return nil, nil
	}

	// Strategy 1: Check if f matches an existing arctan operand.
	for _, ext := range field.Extensions {
		if ext.Type == ExtensionArctan && ext.Operand != nil {
			if IsZeroInField(ext.Operand.Sub(f).Simplify(), field) {
				return []*Extension{ext}, nil
			}
			// Check scalar multiple: arctan(n·a) for small integer n
			if !ext.Operand.IsZero() {
				ratio := f.Div(ext.Operand)
				if IsConstantWithDerivation(ratio, field.DerivOp) {
					if n, ok := rationalFuncAsRat(ratio); ok && n.IsInt() {
						if nVal, ok := ratIntegerInRange(n, -10, 10); ok && nVal != 0 {
							return []*Extension{ext}, nil
						}
					}
				}
			}
		}
	}

	// Strategy 2: Q-linear combination check on structure basis.
	terms := buildStructureTheoremBasis(field)
	if len(terms) == 0 {
		return nil, nil
	}
	derivs := make([]*RationalFunc, len(terms))
	for i, term := range terms {
		derivs[i] = term.deriv
	}

	coeffs, ok, err := solveConstantLinearCombinationRF(DfOverOnePlusFSq, derivs, field.DerivOp, field)
	if err != nil || !ok {
		return nil, err
	}

	// Report which existing extensions contribute.
	var deps []*Extension
	seen := make(map[string]struct{})
	for i, c := range coeffs {
		if c == nil || c.IsZero() {
			continue
		}
		ext := terms[i].ext
		if ext == nil {
			continue
		}
		if _, exists := seen[ext.Var]; exists {
			continue
		}
		seen[ext.Var] = struct{}{}
		deps = append(deps, ext)
	}
	return deps, nil
}

// CheckPrimitiveDependency checks if a new primitive with derivative Dt is algebraically
// dependent on existing extensions per the Rothstein-Caviness Structure Theorem (Theorem 9.4.1).
//
// A primitive t with Dt is dependent if Dt is a Q-linear combination of:
//   - D(log uᵢ) = Duᵢ/uᵢ for existing log extensions
//   - D(θⱼ) for existing primitives (exp operands, arctan, general primitives)
//
// This generalizes the Risch structure theorem to log-explicit Liouvillian extensions.
//
// Returns:
//   - deps: The existing extensions that create the dependency, or nil if independent
//   - error: If dependency check fails
func CheckPrimitiveDependency(Dt *RationalFunc, field *DifferentialField) ([]*Extension, error) {
	if Dt == nil || field == nil || field.DerivOp == nil {
		return nil, nil
	}

	Dt = Dt.Simplify()

	// If Dt = 0, this is a constant primitive (trivially dependent on nothing specific).
	if Dt.IsZero() {
		return nil, nil
	}

	// Strategy 1: Check if Dt exactly matches an existing primitive's derivative.
	for _, ext := range field.Extensions {
		var extDeriv *RationalFunc
		switch ext.Type {
		case ExtensionLog, ExtensionArctan, ExtensionPrimitive,
			ExtensionErf, ExtensionEi, ExtensionLi, ExtensionSi, ExtensionCi, ExtensionLi2, ExtensionTi2, ExtensionClausen2, ExtensionEllipticF, ExtensionEllipticE,
			ExtensionFresnelS, ExtensionFresnelC, ExtensionGammaInc, ExtensionDigamma, ExtensionPolyGamma, ExtensionIncompleteBeta,
			ExtensionArcsin, ExtensionArccos, ExtensionArcsec, ExtensionArccsc, ExtensionArccot:
			extDeriv = ext.Deriv
		}
		if extDeriv != nil && !extDeriv.IsZero() {
			// Check if Dt = c · D(ext) for some constant c. Evaluate the constancy
			// test modulo the algebraic relations of the tower: when the field has
			// an algebraic generator (e.g. sqrt(1-x^2)), the ratio is a rational
			// function over that algebraic tower, and a plain Simplify-based
			// constancy test lets the generator degree grow unboundedly and blows
			// up (the int(x*arctan(x)/sqrt(1-x^2)) hang — two arctan primitives
			// whose arguments involve sqrt(1-x^2)). See IsConstantUnderFieldDerivation.
			ratio := Dt.Div(extDeriv)
			if IsConstantUnderFieldDerivation(ratio, field) {
				return []*Extension{ext}, nil
			}
		}
	}

	// Strategy 2: Full Q-linear combination check per Theorem 9.4.1.
	// Build the structure theorem basis including all extension types.
	terms := buildStructureTheoremBasis(field)
	if len(terms) == 0 {
		return nil, nil
	}

	derivs := make([]*RationalFunc, len(terms))
	for i, term := range terms {
		derivs[i] = term.deriv
	}

	coeffs, ok, err := solveConstantLinearCombinationRF(Dt, derivs, field.DerivOp, field)
	if err != nil || !ok {
		return nil, err
	}

	// Check that the linear combination actually equals Dt.
	sum := rationalZero
	var deps []*Extension
	seen := make(map[string]struct{})
	for i, c := range coeffs {
		if c == nil || c.IsZero() {
			continue
		}
		sum = sum.Add(derivs[i].Mul(c))
		ext := terms[i].ext
		if ext == nil {
			continue
		}
		if _, exists := seen[ext.Var]; exists {
			continue
		}
		seen[ext.Var] = struct{}{}
		deps = append(deps, ext)
	}

	if !IsZeroInField(sum.Sub(Dt).Simplify(), field) {
		// Linear combination doesn't actually equal Dt.
		return nil, nil
	}

	return deps, nil
}

// solveConstantLinearCombinationRF attempts to solve target = Σ c_i*basis_i with
// c_i ∈ Const(K). It returns one particular solution (free variables set to 0)
// when it exists.
func solveConstantLinearCombinationRF(target *RationalFunc, basis []*RationalFunc, D *DiffOperator, field *DifferentialField) ([]*RationalFunc, bool, error) {
	if D == nil {
		return solveConstantLinearCombinationRFQ(target, basis)
	}
	if target == nil {
		target = rationalZero
	}
	target = target.Simplify()

	full := make([]*RationalFunc, len(basis))
	for i := range full {
		full[i] = rationalZero
	}

	// Normalize target/basis in the algebraic tower to respect constant relations.
	if field != nil {
		var err error
		target, err = ReduceRationalFuncModuloField(target, field)
		if err != nil {
			return nil, false, err
		}
	}

	isZero := func(r *RationalFunc) bool {
		if r == nil {
			return true
		}
		if field != nil {
			return IsZeroInField(r, field)
		}
		return r.IsZero()
	}

	// Filter out zero basis vectors to keep the linear system small.
	type kept struct {
		orig int
		val  *RationalFunc
	}
	var keptBasis []kept
	for i, b := range basis {
		if b == nil {
			continue
		}
		bVal := b.Simplify()
		if field != nil {
			var err error
			bVal, err = ReduceRationalFuncModuloField(bVal, field)
			if err != nil {
				return nil, false, err
			}
		}
		if isZero(bVal) {
			continue
		}
		keptBasis = append(keptBasis, kept{orig: i, val: bVal})
	}

	if len(keptBasis) == 0 {
		return full, isZero(target), nil
	}
	if isZero(target) {
		return full, true, nil
	}

	nums := make([]*PolyMV, len(keptBasis))
	denoms := make([]*PolyMV, len(keptBasis))
	for i, kb := range keptBasis {
		nums[i] = kb.val.Num
		denoms[i] = kb.val.Den
		if denoms[i] == nil || denoms[i].IsZero() {
			return nil, false, fmt.Errorf("solveConstantLinearCombination: invalid denominator")
		}
	}
	if target.Den == nil || target.Den.IsZero() {
		return nil, false, fmt.Errorf("solveConstantLinearCombination: invalid target denominator")
	}

	// Clear denominators with L = the product of the DISTINCT denominators (the target's
	// included): target.Num * (L / target.Den) = Σ c_i * num_i * (L / den_i). The structure-theorem
	// basis repeats its denominators many times (every log and exp-operand derivative over the same
	// a+b*x), and the plain product of all of them inflated the coefficient system for the
	// thirteen-parameter row of batch 09 to 849 monomials; the distinct product is an equivalent
	// common multiple that needs no gcd.
	targetPoly, basisPolys := clearDenominatorsByDistinctProduct(target.Num, target.Den, nums, denoms)

	varCache := make(map[string]bool)
	isConstVar := func(v string) bool {
		if v == "" {
			return true
		}
		if val, ok := varCache[v]; ok {
			return val
		}
		dv := rationalZero
		if D != nil && D.VarDeriv != nil {
			if rf, ok := D.VarDeriv[v]; ok {
				dv = rf
			}
		}
		isConst := IsZeroInField(dv, field)
		varCache[v] = isConst
		return isConst
	}

	targetMap := coeffMapByActiveKey(targetPoly, isConstVar)
	basisMaps := make([]map[string]*RationalFunc, len(keptBasis))
	for i := range keptBasis {
		basisMaps[i] = coeffMapByActiveKey(basisPolys[i], isConstVar)
	}

	keySet := make(map[string]struct{})
	for key := range targetMap {
		keySet[key] = struct{}{}
	}
	for _, m := range basisMaps {
		for key := range m {
			keySet[key] = struct{}{}
		}
	}
	if len(keySet) == 0 {
		return full, true, nil
	}
	keys := make([]string, 0, len(keySet))
	for key := range keySet {
		keys = append(keys, key)
	}
	sort.Strings(keys)

	aug := NewRFMatrix(len(keys), len(keptBasis)+1)
	for r, key := range keys {
		for c := range keptBasis {
			coeff := basisMaps[c][key]
			if coeff == nil || coeff.IsZero() {
				aug.Set(r, c, rationalZero)
				continue
			}
			if field != nil {
				var err error
				coeff, err = ReduceRationalFuncModuloField(coeff, field)
				if err != nil {
					return nil, false, err
				}
			}
			aug.Set(r, c, coeff)
		}
		rhs := targetMap[key]
		if rhs == nil || rhs.IsZero() {
			aug.Set(r, len(keptBasis), rationalZero)
			continue
		}
		if field != nil {
			var err error
			rhs, err = ReduceRationalFuncModuloField(rhs, field)
			if err != nil {
				return nil, false, err
			}
		}
		aug.Set(r, len(keptBasis), rhs)
	}

	A := NewRFMatrix(len(keys), len(keptBasis))
	uVec := make([]*RationalFunc, len(keys))
	for r := 0; r < len(keys); r++ {
		for c := 0; c < len(keptBasis); c++ {
			A.Set(r, c, aug.Get(r, c))
		}
		uVec[r] = aug.Get(r, len(keptBasis))
	}

	var (
		sol []*RationalFunc
		ok  bool
		err error
	)
	if D != nil {
		// A proved-inconsistent K-system has no constant solution; skip the exact
		// elimination over Const(K), which is the cost when Const(K) carries many
		// parameters (see constantCombinationRefutedBySpecialization).
		if constantCombinationRefutedBySpecialization(aug, field, isConstVar) {
			return full, false, nil
		}
		sol, ok, err = SolveConstantSystem(A, uVec, D, field)
		if err != nil || !ok {
			return full, false, err
		}
	} else {
		sol, err = SolveLinearSystemAugmented(aug)
		if err != nil {
			return full, false, nil
		}
	}
	if len(sol) != len(keptBasis) {
		return nil, false, fmt.Errorf("solveConstantLinearCombination: unexpected solution length")
	}

	isConstCoeff := func(r *RationalFunc) bool {
		if field != nil {
			return IsConstantInField(r, field)
		}
		return IsConstantWithDerivation(r, D)
	}

	for i, kb := range keptBasis {
		if sol[i] == nil {
			full[kb.orig] = rationalZero
			continue
		}
		if !isConstCoeff(sol[i]) {
			return nil, false, fmt.Errorf("solveConstantLinearCombination: non-constant coefficient returned")
		}
		if field != nil {
			var err error
			sol[i], err = ReduceRationalFuncModuloField(sol[i], field)
			if err != nil {
				return nil, false, err
			}
		}
		full[kb.orig] = sol[i]
	}

	// Verify the solution against the original rational functions.
	check := rationalZero
	for i, c := range full {
		if c == nil || c.IsZero() || basis[i] == nil || basis[i].IsZero() {
			continue
		}
		check = check.Add(basis[i].Mul(c))
	}
	if !IsZeroInField(check.Sub(target).Simplify(), field) {
		return full, false, nil
	}

	return full, true, nil
}

// coeffMapByActiveKey collects coefficients keyed by monomials in active variables.
// maxConstantCombinationCertificateTerms bounds the size of a polynomial built while checking
// the certificate of constantCombinationRefutedBySpecialization. Above it the certificate is
// abandoned and the exact elimination runs as before, so the bound never affects a verdict.
const maxConstantCombinationCertificateTerms = 200000

// constantCombinationRefutedBySpecialization returns true only when it has PROVED that the
// augmented system aug = [A | u] built by solveConstantLinearCombinationRF has no solution in
// Const(K), so that target is NOT a constant-coefficient combination of the basis. false means
// "not decided here": the caller then runs the exact elimination as before.
//
// The entries of aug are the coefficients of the active-variable monomials, so they lie in the
// constant field: rational functions of the parameters, of the symbolic constants of the tower
// (clog_*, c1 for pi, ...) and of the algebraic constants of ConstField (i, sqrt(2), ...). The
// free constants (D v = 0, no relation registered) are evaluated at a rational point; algebraic
// constants stay symbolic and every zero test is the field's (IsZeroInField), so the evaluation is
// a ring homomorphism from the subring of K generated by the entries (and the inverses of their
// denominators) into the number field Q(alpha).
//
// Certificate (Fredholm alternative). Row-echelon the evaluated system fraction-free. Let r be
// its rank, P the pivot columns, R the ORIGINAL rows that carry the pivots, and i0 an original
// row whose reduced A-part vanished while its u-part did not (the system is inconsistent at the
// point). Over K, let z be the cofactor vector of the (r+1) x r block A[R u {i0}, P]: by Laplace
// expansion z^T A[., j] = 0 for every j in P (a determinant with a repeated column). The two
// EXACT checks are z^T A[., j] = 0 in K for every j not in P, and z^T u != 0 in K (the bordered
// minor with u; it is nonzero at the point, hence in K). They hold only if the system is
// inconsistent: a solution c would give z^T u = z^T A c = 0. A point that leaves the system
// consistent, or where some bordered minor survives (rank_K A > r, an unlucky point), decides
// nothing. Row scaling by the nonzero entry denominators changes neither rank nor solvability.
//
// The full-column-rank certificate of augmentedSystemInconsistentBySpecialization is the case
// P = all columns; it never fires here, because the structure-theorem basis is heavily dependent
// (D of an exp operand p*log(a+b*x) is p times D of the log), rank 4 of 9 columns on the row below.
//
// Why (Ferratica-razx0). The li fallback route builds li(u) for every log argument of
// the integrand, and AddPrimitiveExtension asks CheckPrimitiveDependency whether u'/log(u) is a
// constant combination of the tower's log and exp-operand derivatives. For the RUBI 3.2.2 row
// log(e*(f*(a+b*x)^p*(c+d*x)^q)^r)/(x*log(i*(j*(h*x)^t)^u)) the constant field carries 13
// parameters, 4 symbolic log constants and the imaginary unit, the systems reach 849 x 14, and
// constantSystemRowEchelon spent 90 minutes in PolyMVGCD proving "no" for every one of them.
func constantCombinationRefutedBySpecialization(aug *RFMatrix, field *DifferentialField, isConstVar func(string) bool) bool {
	if aug == nil || isConstVar == nil || aug.Cols < 2 || aug.Rows < 1 {
		return false
	}
	cols := aug.Cols - 1

	vars := make(map[string]struct{})
	for i := 0; i < aug.Rows; i++ {
		for j := 0; j < aug.Cols; j++ {
			e := aug.Get(i, j)
			if e == nil || e.IsZero() {
				continue
			}
			for _, v := range collectPolyVariables(e.Num) {
				vars[v] = struct{}{}
			}
			for _, v := range collectPolyVariables(e.Den) {
				vars[v] = struct{}{}
			}
		}
	}
	if len(vars) == 0 {
		// Entries in Q: the exact elimination is cheap and decides.
		return false
	}
	var free []string
	for v := range vars {
		if !isConstVar(v) {
			return false
		}
		if field != nil {
			if field.GetAlgebraicConstant(v) != nil || (field.ConstField != nil && field.ConstField.ConstVar == v) {
				continue // related constant: stays symbolic, the field's zero test knows its relation
			}
			for _, ext := range field.Extensions {
				if ext != nil && ext.Var == v {
					return false // a tower generator inside a constant system: not handled here
				}
			}
		}
		free = append(free, v)
	}
	if len(free) == 0 {
		// A number-field system: the exact elimination is cheap.
		return false
	}
	sort.Strings(free)

	zero := func(p *PolyMV) bool {
		if p == nil || p.IsZero() {
			return true
		}
		if field == nil {
			return false
		}
		return IsZeroInField(NewRationalFunc(p, polyOne), field)
	}
	reduce := func(p *PolyMV) *PolyMV {
		if p == nil || field == nil || !field.HasAlgebraicConstants() {
			return p
		}
		r, err := ReduceRationalFuncModuloField(NewRationalFunc(p, polyOne), field)
		if err != nil || r == nil || r.Num == nil || r.Den == nil || r.Den.Var != "" || r.Den.Const == nil {
			return p
		}
		c := r.Den.Const
		if c.Sign() == 0 {
			return p
		}
		if c.Cmp(big.NewRat(1, 1)) == 0 {
			return r.Num
		}
		return r.Num.Mul(NewPolyConst(new(big.Rat).Inv(c)))
	}
	// scaleRow clears the denominators of one row by the product of the others' denominators.
	scaleRow := func(entries []*RationalFunc) ([]*PolyMV, bool) {
		n := len(entries)
		dens := make([]*PolyMV, n)
		for j, e := range entries {
			if e == nil || e.Den == nil || e.Den.IsZero() || zero(e.Den) {
				return nil, false
			}
			dens[j] = e.Den
		}
		prefix := make([]*PolyMV, n+1)
		suffix := make([]*PolyMV, n+1)
		prefix[0], suffix[n] = polyOne, polyOne
		for j := 0; j < n; j++ {
			prefix[j+1] = reduce(prefix[j].Mul(dens[j]))
		}
		for j := n - 1; j >= 0; j-- {
			suffix[j] = reduce(dens[j].Mul(suffix[j+1]))
		}
		out := make([]*PolyMV, n)
		for j, e := range entries {
			if e.Num == nil || e.Num.IsZero() {
				out[j] = NewPolyZero()
				continue
			}
			out[j] = reduce(e.Num.Mul(prefix[j]).Mul(suffix[j+1]))
			if polyMVTermCount(out[j]) > maxConstantCombinationCertificateTerms {
				return nil, false
			}
		}
		return out, true
	}

	// Row cost: the size of the exact entries. The certificate's determinants are built from the
	// chosen rows, so pivots and the witness row are taken from the sparsest candidates.
	rowCost := make([]int, aug.Rows)
	for i := 0; i < aug.Rows; i++ {
		for j := 0; j < aug.Cols; j++ {
			if e := aug.Get(i, j); e != nil && !e.IsZero() {
				rowCost[i] += polyMVTermCount(e.Num) + polyMVTermCount(e.Den)
			}
		}
	}

	primes := rtSpecializationPrimes(maxInconsistencySpecializationPoints * len(free))
	for k := 0; k < maxInconsistencySpecializationPoints; k++ {
		subs := rtSpecializationSubs(free, primes, k)

		// Evaluate the free constants and clear denominators row by row.
		M := make([][]*PolyMV, aug.Rows)
		pointOK := true
		for i := 0; i < aug.Rows && pointOK; i++ {
			row := make([]*RationalFunc, aug.Cols)
			for j := 0; j < aug.Cols; j++ {
				e := aug.Get(i, j)
				if e == nil || e.IsZero() {
					row[j] = rationalZero
					continue
				}
				v, err := substituteInRational(e, subs)
				if err != nil || v == nil {
					pointOK = false
					break
				}
				row[j] = v.Simplify()
			}
			if !pointOK {
				break
			}
			scaled, ok := scaleRow(row)
			if !ok {
				pointOK = false
				break
			}
			M[i] = scaled
		}
		if !pointOK {
			continue
		}

		// Fraction-free row echelon of the A-part, tracking the original rows.
		rowIdx := make([]int, aug.Rows)
		for i := range rowIdx {
			rowIdx[i] = i
		}
		var pivotCols, pivotRows []int
		pivotRow := 0
		for col := 0; col < cols && pivotRow < aug.Rows; col++ {
			piv := -1
			for r := pivotRow; r < aug.Rows; r++ {
				if zero(M[r][col]) {
					continue
				}
				if piv < 0 || rowCost[rowIdx[r]] < rowCost[rowIdx[piv]] {
					piv = r
				}
			}
			if piv < 0 {
				continue
			}
			M[pivotRow], M[piv] = M[piv], M[pivotRow]
			rowIdx[pivotRow], rowIdx[piv] = rowIdx[piv], rowIdx[pivotRow]
			pv := M[pivotRow][col]
			for r := pivotRow + 1; r < aug.Rows; r++ {
				f := M[r][col]
				if zero(f) {
					M[r][col] = NewPolyZero()
					continue
				}
				for j := col + 1; j < aug.Cols; j++ {
					M[r][j] = reduce(pv.Mul(M[r][j]).Sub(f.Mul(M[pivotRow][j])))
				}
				M[r][col] = NewPolyZero()
			}
			pivotCols = append(pivotCols, col)
			pivotRows = append(pivotRows, rowIdx[pivotRow])
			pivotRow++
		}
		r := len(pivotCols)

		// Inconsistency at the point: a reduced row with zero A-part and nonzero u-part.
		i0 := -1
		for i := r; i < aug.Rows; i++ {
			if zero(M[i][cols]) {
				continue
			}
			if i0 < 0 || rowCost[rowIdx[i]] < rowCost[i0] {
				i0 = rowIdx[i]
			}
		}
		if i0 < 0 {
			continue // consistent at this point: nothing to certify
		}

		// Exact certificate on the original rows R u {i0}.
		rows := append(append([]int{}, pivotRows...), i0)
		exact := make([][]*PolyMV, len(rows))
		exactOK := true
		for k2, ri := range rows {
			entries := make([]*RationalFunc, aug.Cols)
			for j := 0; j < aug.Cols; j++ {
				e := aug.Get(ri, j)
				if e == nil {
					e = rationalZero
				}
				entries[j] = e
			}
			scaled, ok := scaleRow(entries)
			if !ok {
				exactOK = false
				break
			}
			exact[k2] = scaled
		}
		if !exactOK {
			return false
		}
		// z_k = (-1)^k det(A[rows minus k, P]).
		z := make([]*PolyMV, len(rows))
		for k2 := range rows {
			minor := make([][]*PolyMV, 0, r)
			for m := range rows {
				if m == k2 {
					continue
				}
				line := make([]*PolyMV, r)
				for c, pc := range pivotCols {
					line[c] = exact[m][pc]
				}
				minor = append(minor, line)
			}
			det, ok := polyMVDetLaplace(minor, maxConstantCombinationCertificateTerms)
			if !ok {
				return false
			}
			det = reduce(det)
			if k2%2 == 1 {
				det = det.Neg()
			}
			z[k2] = det
		}
		combine := func(col int) (*PolyMV, bool) {
			acc := NewPolyZero()
			for k2 := range rows {
				if z[k2] == nil || z[k2].IsZero() || exact[k2][col].IsZero() {
					continue
				}
				acc = acc.Add(z[k2].Mul(exact[k2][col]))
				if polyMVTermCount(acc) > maxConstantCombinationCertificateTerms {
					return nil, false
				}
			}
			return reduce(acc), true
		}
		isPivot := make(map[int]bool, r)
		for _, pc := range pivotCols {
			isPivot[pc] = true
		}
		certified := true
		for j := 0; j < cols && certified; j++ {
			if isPivot[j] {
				continue
			}
			s, ok := combine(j)
			if !ok {
				return false
			}
			if !zero(s) {
				certified = false // rank_K A exceeds the rank at this point: try another point
			}
		}
		if !certified {
			continue
		}
		s, ok := combine(cols)
		if !ok || zero(s) {
			return false
		}
		return true
	}
	return false
}

// polyMVDetLaplace is the determinant of a square PolyMV matrix by Laplace expansion along
// successive rows with memoization on the set of used columns (O(n 2^n) products, no division,
// so it needs no exact-division or gcd over the constant field). Intermediates are not reduced
// modulo any relation (the caller reduces the result once: a reduction per partial sum cost more
// than the products on 13-variable entries); false when a partial sum exceeds termCap terms.
func polyMVDetLaplace(m [][]*PolyMV, termCap int) (*PolyMV, bool) {
	n := len(m)
	if n == 0 {
		return polyOne, true
	}
	if n > 30 {
		return nil, false
	}
	memo := make(map[uint32]*PolyMV)
	var rec func(row int, mask uint32) (*PolyMV, bool)
	rec = func(row int, mask uint32) (*PolyMV, bool) {
		if row == n {
			return polyOne, true
		}
		if v, ok := memo[mask]; ok {
			return v, true
		}
		acc := NewPolyZero()
		sign := 1
		for c := 0; c < n; c++ {
			if mask&(1<<uint(c)) != 0 {
				continue
			}
			e := m[row][c]
			if e != nil && !e.IsZero() {
				sub, ok := rec(row+1, mask|(1<<uint(c)))
				if !ok {
					return nil, false
				}
				if !sub.IsZero() {
					term := e.Mul(sub)
					if sign < 0 {
						term = term.Neg()
					}
					acc = acc.Add(term)
					if polyMVTermCount(acc) > termCap {
						return nil, false
					}
				}
			}
			sign = -sign
		}
		memo[mask] = acc
		return acc, true
	}
	return rec(0, 0)
}

// polyMVTermCount counts the monomials of p (coefficients expanded recursively).
func polyMVTermCount(p *PolyMV) int {
	if p == nil {
		return 0
	}
	if p.Var == "" {
		if p.Const == nil || p.Const.Sign() == 0 {
			return 0
		}
		return 1
	}
	n := 0
	for t := p.Head; t != nil; t = t.Next {
		n += polyMVTermCount(t.Coeff)
	}
	return n
}

func coeffMapByActiveKey(p *PolyMV, isConstVar func(string) bool) map[string]*RationalFunc {
	if p == nil || p.IsZero() {
		return nil
	}
	dp := polyMVToDense(p)
	if len(dp) == 0 {
		return nil
	}
	cache := make(map[string]map[string]int)
	res := make(map[string]*RationalFunc)
	for key, coeff := range dp {
		if coeff == nil || coeff.Sign() == 0 {
			continue
		}
		exps := decodeMonomialCached(key, cache)
		active := make(map[string]int)
		constant := make(map[string]int)
		for v, exp := range exps {
			if isConstVar(v) {
				constant[v] = exp
			} else {
				active[v] = exp
			}
		}
		activeKey := encodeMonomial(active)
		constKey := encodeMonomial(constant)
		coeffPoly := densePolyToPolyMV(densePoly{constKey: new(big.Rat).Set(coeff)})
		coeffRF := NewRationalFunc(coeffPoly, polyOne)
		if existing, ok := res[activeKey]; ok {
			res[activeKey] = existing.Add(coeffRF)
		} else {
			res[activeKey] = coeffRF
		}
	}
	return res
}

// clearDenominatorsByDistinctProduct multiplies target = targetNum/targetDen and the basis
// elements num_i/den_i by L, the product of the DISTINCT denominators among them, and returns the
// resulting polynomials targetNum*(L/targetDen) and num_i*(L/den_i). L is a common multiple of
// every denominator, so the cleared system is equivalent to the original one; it is computed
// without division (L/den is the product of the other distinct denominators).
func clearDenominatorsByDistinctProduct(targetNum, targetDen *PolyMV, nums, denoms []*PolyMV) (*PolyMV, []*PolyMV) {
	var distinct []*PolyMV
	index := make(map[string]int)
	classOf := func(den *PolyMV) int {
		key := den.String()
		if idx, ok := index[key]; ok {
			return idx
		}
		idx := len(distinct)
		index[key] = idx
		distinct = append(distinct, den)
		return idx
	}
	targetClass := classOf(targetDen)
	classes := make([]int, len(denoms))
	for i, den := range denoms {
		classes[i] = classOf(den)
	}
	n := len(distinct)
	prefix := make([]*PolyMV, n+1)
	suffix := make([]*PolyMV, n+1)
	prefix[0], suffix[n] = polyOne, polyOne
	for i := 0; i < n; i++ {
		prefix[i+1] = prefix[i].Mul(distinct[i])
	}
	for i := n - 1; i >= 0; i-- {
		suffix[i] = distinct[i].Mul(suffix[i+1])
	}
	others := func(class int) *PolyMV { return prefix[class].Mul(suffix[class+1]) }
	targetPoly := targetNum.Mul(others(targetClass))
	cleared := make([]*PolyMV, len(nums))
	for i := range nums {
		cleared[i] = nums[i].Mul(others(classes[i]))
	}
	return targetPoly, cleared
}

// solveConstantLinearCombinationRFQ solves the constant-combination problem assuming
// coefficients live in Q.
func solveConstantLinearCombinationRFQ(target *RationalFunc, basis []*RationalFunc) ([]*RationalFunc, bool, error) {
	if target == nil {
		target = rationalZero
	}
	target = target.Simplify()

	full := make([]*RationalFunc, len(basis))
	for i := range full {
		full[i] = rationalZero
	}

	// Filter out zero basis vectors to keep the linear system small.
	type kept struct {
		orig int
		val  *RationalFunc
	}
	var keptBasis []kept
	for i, b := range basis {
		if b == nil || b.IsZero() {
			continue
		}
		keptBasis = append(keptBasis, kept{orig: i, val: b.Simplify()})
	}

	if len(keptBasis) == 0 {
		return full, target.IsZero(), nil
	}
	if target.IsZero() {
		return full, true, nil
	}

	nums := make([]*PolyMV, len(keptBasis))
	denoms := make([]*PolyMV, len(keptBasis))
	for i, kb := range keptBasis {
		nums[i] = kb.val.Num
		denoms[i] = kb.val.Den
		if denoms[i] == nil || denoms[i].IsZero() {
			return nil, false, fmt.Errorf("solveConstantLinearCombination: invalid denominator")
		}
	}
	if target.Den == nil || target.Den.IsZero() {
		return nil, false, fmt.Errorf("solveConstantLinearCombination: invalid target denominator")
	}

	// Clear denominators with the product of the distinct denominators (see the K variant).
	targetPoly, cleared := clearDenominatorsByDistinctProduct(target.Num, target.Den, nums, denoms)
	basisPolys := make([]densePoly, len(keptBasis))
	for i := range keptBasis {
		basisPolys[i] = polyMVToDense(cleared[i])
	}
	targetDense := polyMVToDense(targetPoly)

	keySet := make(map[string]struct{})
	for key := range targetDense {
		keySet[key] = struct{}{}
	}
	for _, d := range basisPolys {
		for key := range d {
			keySet[key] = struct{}{}
		}
	}
	if len(keySet) == 0 {
		return full, true, nil
	}
	keys := make([]string, 0, len(keySet))
	for key := range keySet {
		keys = append(keys, key)
	}
	sort.Strings(keys)

	aug := NewRFMatrix(len(keys), len(keptBasis)+1)
	for r, key := range keys {
		for c := range keptBasis {
			coeff := basisPolys[c][key]
			if coeff == nil || coeff.Sign() == 0 {
				aug.Set(r, c, rationalZero)
			} else {
				aug.Set(r, c, NewRationalConst(coeff))
			}
		}
		rhs := targetDense[key]
		if rhs == nil || rhs.Sign() == 0 {
			aug.Set(r, len(keptBasis), rationalZero)
		} else {
			aug.Set(r, len(keptBasis), NewRationalConst(rhs))
		}
	}

	sol, err := SolveLinearSystemAugmented(aug)
	if err != nil {
		return full, false, nil
	}
	if len(sol) != len(keptBasis) {
		return nil, false, fmt.Errorf("solveConstantLinearCombination: unexpected solution length")
	}

	for i, kb := range keptBasis {
		if sol[i] == nil {
			full[kb.orig] = rationalZero
			continue
		}
		if !sol[i].IsConstant() {
			return nil, false, fmt.Errorf("solveConstantLinearCombination: non-constant coefficient returned")
		}
		if _, ok := rationalFuncAsRat(sol[i]); !ok {
			return nil, false, fmt.Errorf("solveConstantLinearCombination: coefficient not in Q")
		}
		full[kb.orig] = sol[i]
	}

	// Verify the solution against the original rational functions.
	check := rationalZero
	for i, c := range full {
		if c == nil || c.IsZero() || basis[i] == nil || basis[i].IsZero() {
			continue
		}
		check = check.Add(basis[i].Mul(c))
	}
	if !check.Sub(target).Simplify().IsZero() {
		return full, false, nil
	}

	return full, true, nil
}
