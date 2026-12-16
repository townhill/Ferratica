package polynomial

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
)

// WZVerifyString verifies a Wilf-Zeilberger certificate R(n,k) for the
// standardized summand F(n,k)=summand/rhs by checking
//
//	F(n+1,k)-F(n,k) = G(n,k+1)-G(n,k),  G=R*F.
//
// The verification is performed through exact shift ratios, so binomial and
// factorial factors are cancelled symbolically before the residual is tested.
func WZVerifyString(summandRaw, rhsRaw, certRaw, nRaw, kRaw string) (string, error) {
	nVar := normalizeStandaloneVariable(nRaw, "n")
	kVar := normalizeStandaloneVariable(kRaw, "k")
	FExpr, FText, err := wzStandardizedSummand(summandRaw, rhsRaw)
	if err != nil {
		return "", err
	}
	certRF, _, err := parseStandaloneRational(certRaw, kVar)
	if err != nil {
		return "", fmt.Errorf("wz_verify: certificate must be rational in %s,%s: %w", nVar, kVar, err)
	}
	residual, fnRatio, fkRatio, err := wzCertificateResidual(FExpr, certRF, nVar, kVar)
	if err != nil {
		return "", err
	}
	verified := residual.Simplify().IsZero()

	lines := []string{
		"source = A=B WZ Phenomenon lines 4225-4264 and certificate procedure lines 4302-4337",
		"standardized_summand = " + FText,
		"certificate = " + certRF.String(),
		"F_n_shift_ratio = " + fnRatio.String(),
		"F_k_shift_ratio = " + fkRatio.String(),
		fmt.Sprintf("certificate_verified = %t", verified),
		"residual = " + residual.String(),
		"boundary_obligations = verify G(n,k)->0 at the summation boundaries before concluding the summed identity",
		"initial_condition_obligation = verify the standardized sum for one n-value, typically n=0",
	}
	if verified {
		lines = append(lines, "conclusion = WZ equation certified; the identity follows once the stated boundary and initial obligations hold")
	} else {
		lines = append(lines, "conclusion = certificate rejected")
	}
	return strings.Join(lines, "\n"), nil
}

// WZCertificateString attempts to discover a WZ certificate by applying
// Gosper's algorithm to F(n+1,k)-F(n,k), as described in A=B lines 4330-4337.
func WZCertificateString(summandRaw, rhsRaw, nRaw, kRaw string) (string, error) {
	nVar := normalizeStandaloneVariable(nRaw, "n")
	kVar := normalizeStandaloneVariable(kRaw, "k")
	FExpr, FText, err := wzStandardizedSummand(summandRaw, rhsRaw)
	if err != nil {
		return "", err
	}
	fnRatio, err := wzShiftRatioExpr(FExpr, nVar)
	if err != nil {
		return "", fmt.Errorf("wz_certificate: failed F(n+1,k)/F(n,k): %w", err)
	}
	fkRatio, err := wzShiftRatioExpr(FExpr, kVar)
	if err != nil {
		return "", fmt.Errorf("wz_certificate: failed F(n,k+1)/F(n,k): %w", err)
	}
	dOverF := fnRatio.Sub(rationalOne).Simplify()
	if dOverF.IsZero() {
		return strings.Join([]string{
			"source = A=B WZ certificate discovery lines 4330-4337",
			"standardized_summand = " + FText,
			"certificate = 0",
			"certificate_verified = true",
			"reason = F(n+1,k)=F(n,k), so the WZ mate G=0 is sufficient",
		}, "\n"), nil
	}
	if cert, ok, err := wzCertificateByRationalAnsatz(dOverF, fkRatio, kVar); err != nil {
		return "", err
	} else if ok {
		residual, _, _, err := wzCertificateResidual(FExpr, cert, nVar, kVar)
		if err != nil {
			return "", err
		}
		verified := residual.Simplify().IsZero()
		return strings.Join([]string{
			"source = A=B WZ certificate discovery lines 4330-4337",
			"standardized_summand = " + FText,
			"method = Gosper-equation rational ansatz",
			"certificate = " + cert.String(),
			fmt.Sprintf("certificate_verified = %t", verified),
			"residual = " + residual.String(),
			"boundary_obligations = verify G(n,k)->0 at the summation boundaries before concluding the summed identity",
			"initial_condition_obligation = verify the standardized sum for one n-value, typically n=0",
		}, "\n"), nil
	}
	dOverFShift, err := algorithmHyperShiftRationalFunc(dOverF, kVar, 1)
	if err != nil {
		return "", fmt.Errorf("wz_certificate: failed shifting D/F in %s: %w", kVar, err)
	}
	dRatio := dOverFShift.Div(dOverF).Mul(fkRatio).Simplify()
	a := RationalFuncToPolyOverField(NewRationalFunc(dRatio.Num, polyOne), kVar)
	b := RationalFuncToPolyOverField(NewRationalFunc(dRatio.Den, polyOne), kVar)
	gosper, err := GosperSummationFromRatio(a, b)
	if err != nil {
		return "", fmt.Errorf("wz_certificate: Gosper failed: %w", err)
	}
	if gosper == nil || !gosper.HasSolution {
		return strings.Join([]string{
			"source = A=B WZ certificate discovery lines 4330-4337",
			"standardized_summand = " + FText,
			"result = no WZ certificate found by Gosper for F(n+1,k)-F(n,k)",
		}, "\n"), nil
	}
	uRF, err := PolyOverFieldToRationalFuncMultivariate(gosper.U)
	if err != nil {
		return "", err
	}
	vRF, err := PolyOverFieldToRationalFuncMultivariate(gosper.V)
	if err != nil {
		return "", err
	}
	tau := uRF.Div(vRF).Simplify()
	cert := tau.Mul(dOverF).Simplify()
	residual, _, _, err := wzCertificateResidual(FExpr, cert, nVar, kVar)
	if err != nil {
		return "", err
	}
	verified := residual.Simplify().IsZero()
	return strings.Join([]string{
		"source = A=B WZ certificate discovery lines 4330-4337",
		"standardized_summand = " + FText,
		"gosper_tau = " + tau.String(),
		"certificate = " + cert.String(),
		fmt.Sprintf("certificate_verified = %t", verified),
		"residual = " + residual.String(),
		"boundary_obligations = verify G(n,k)->0 at the summation boundaries before concluding the summed identity",
		"initial_condition_obligation = verify the standardized sum for one n-value, typically n=0",
	}, "\n"), nil
}

func wzCertificateByRationalAnsatz(dOverF, fkRatio *RationalFunc, kVar string) (*RationalFunc, bool, error) {
	candidates := wzCertificateDenominatorCandidates(dOverF, fkRatio, kVar)
	for _, den := range candidates {
		degDen := wzPolyDegreeInVar(den, kVar)
		maxDeg := max(3, degDen+2)
		if maxDeg > 8 {
			maxDeg = 8
		}
		for degree := 0; degree <= maxDeg; degree++ {
			cert, ok, err := wzSolveCertificateWithDenominator(dOverF, fkRatio, den, degree, kVar)
			if err != nil {
				return nil, false, err
			}
			if !ok || cert == nil {
				continue
			}
			residual := wzCertificateResidualFromRatios(dOverF, fkRatio, cert, kVar)
			if residual.Simplify().IsZero() {
				return cert.Simplify(), true, nil
			}
		}
	}
	return nil, false, nil
}

func wzCertificateDenominatorCandidates(dOverF, fkRatio *RationalFunc, kVar string) []*PolyMV {
	raw := []*PolyMV{polyOne}
	if dOverF != nil && dOverF.Den != nil && !dOverF.Den.IsZero() {
		raw = append(raw, dOverF.Den)
		if shifted, err := algorithmHyperShiftRationalFunc(NewRationalFunc(dOverF.Den, polyOne), kVar, -1); err == nil && shifted != nil && shifted.Den.IsOne() {
			raw = append(raw, shifted.Num)
		}
	}
	if fkRatio != nil && fkRatio.Den != nil && !fkRatio.Den.IsZero() {
		raw = append(raw, fkRatio.Den)
	}
	if dOverF != nil && fkRatio != nil && dOverF.Den != nil && fkRatio.Den != nil {
		raw = append(raw, dOverF.Den.Mul(fkRatio.Den))
	}
	var out []*PolyMV
	seen := map[string]bool{}
	for _, den := range raw {
		if den == nil || den.IsZero() {
			continue
		}
		key := den.String()
		if !seen[key] {
			seen[key] = true
			out = append(out, den)
		}
	}
	return out
}

func wzSolveCertificateWithDenominator(dOverF, fkRatio *RationalFunc, den *PolyMV, degree int, kVar string) (*RationalFunc, bool, error) {
	if den == nil || den.IsZero() || degree < 0 {
		return nil, false, nil
	}
	basis := make([]*RationalFunc, degree+1)
	contribs := make([]*RationalFunc, degree+1)
	for j := 0; j <= degree; j++ {
		num := polyOne
		if j > 0 {
			num = NewPolyMVTerm(kVar, j)
		}
		basis[j] = NewRationalFunc(num, den).Simplify()
		shifted, err := algorithmHyperShiftRationalFunc(basis[j], kVar, 1)
		if err != nil {
			return nil, false, err
		}
		contribs[j] = shifted.Mul(fkRatio).Sub(basis[j]).Simplify()
	}
	sol, ok, err := wzSolveRFLinearCombination(contribs, dOverF, kVar)
	if err != nil || !ok {
		return nil, ok, err
	}
	cert := rationalZero
	for j, coeff := range sol {
		if coeff == nil || coeff.IsZero() {
			continue
		}
		cert = cert.Add(coeff.Mul(basis[j])).Simplify()
	}
	if cert.IsZero() {
		return nil, false, nil
	}
	return cert.Simplify(), true, nil
}

func wzSolveRFLinearCombination(contribs []*RationalFunc, rhs *RationalFunc, kVar string) ([]*RationalFunc, bool, error) {
	nVars := len(contribs)
	if nVars == 0 {
		return nil, false, nil
	}
	dens := make([]*PolyMV, 0, nVars+1)
	for _, c := range contribs {
		if c == nil {
			dens = append(dens, polyOne)
		} else {
			dens = append(dens, c.Den)
		}
	}
	if rhs == nil {
		rhs = rationalZero
	}
	dens = append(dens, rhs.Den)
	commonDen := polyOne
	for _, den := range dens {
		if den == nil || den.IsZero() {
			return nil, false, fmt.Errorf("wz ansatz: invalid denominator")
		}
		commonDen = commonDen.Mul(den)
	}

	scaled := make([]*PolyOverField, nVars)
	maxDeg := 0
	for i, c := range contribs {
		poly, err := wzScaleRationalNumeratorByCommonDen(c, commonDen, kVar)
		if err != nil {
			return nil, false, err
		}
		scaled[i] = poly
		if poly != nil && !poly.IsZero() && poly.Degree() > maxDeg {
			maxDeg = poly.Degree()
		}
	}
	rhsPoly, err := wzScaleRationalNumeratorByCommonDen(rhs, commonDen, kVar)
	if err != nil {
		return nil, false, err
	}
	if rhsPoly != nil && !rhsPoly.IsZero() && rhsPoly.Degree() > maxDeg {
		maxDeg = rhsPoly.Degree()
	}
	aug := NewRFMatrix(maxDeg+1, nVars+1)
	for exp := 0; exp <= maxDeg; exp++ {
		for col, poly := range scaled {
			aug.Set(exp, col, getCoefficientForNonlinear(poly, exp))
		}
		aug.Set(exp, nVars, getCoefficientForNonlinear(rhsPoly, exp))
	}
	sol, err := SolveLinearSystemAugmented(aug)
	if err != nil {
		return nil, false, nil
	}
	return sol, true, nil
}

func wzScaleRationalNumeratorByCommonDen(r *RationalFunc, commonDen *PolyMV, kVar string) (*PolyOverField, error) {
	if r == nil || r.IsZero() {
		return NewPolyOverFieldZero(), nil
	}
	mult, err := PolyMVExactDiv(commonDen, r.Den)
	if err != nil {
		return nil, err
	}
	return polyMVToPolyOverFieldByVar(r.Num.Mul(mult), kVar)
}

func wzCertificateResidualFromRatios(dOverF, fkRatio, cert *RationalFunc, kVar string) *RationalFunc {
	certShift, err := algorithmHyperShiftRationalFunc(cert, kVar, 1)
	if err != nil {
		return NewRationalFuncFromInt(1)
	}
	return dOverF.Sub(certShift.Mul(fkRatio)).Add(cert).Simplify()
}

func wzPolyDegreeInVar(p *PolyMV, variable string) int {
	pof, err := polyMVToPolyOverFieldByVar(p, variable)
	if err != nil || pof == nil || pof.IsZero() {
		return 0
	}
	return pof.Degree()
}

func wzStandardizedSummand(summandRaw, rhsRaw string) (ast.Expr, string, error) {
	summandRaw = strings.TrimSpace(summandRaw)
	rhsRaw = strings.TrimSpace(rhsRaw)
	if summandRaw == "" {
		return nil, "", fmt.Errorf("wz: summand must not be empty")
	}
	FText := summandRaw
	if rhsRaw != "" && rhsRaw != "0" && rhsRaw != "1" {
		FText = "(" + summandRaw + ")/(" + rhsRaw + ")"
	}
	parsed, err := parseStandaloneExpr(FText)
	if err != nil {
		return nil, "", fmt.Errorf("wz: failed to parse standardized summand: %w", err)
	}
	return parsed, ast.Format(parsed), nil
}

func wzCertificateResidual(FExpr ast.Expr, cert *RationalFunc, nVar, kVar string) (*RationalFunc, *RationalFunc, *RationalFunc, error) {
	fnRatio, err := wzShiftRatioExpr(FExpr, nVar)
	if err != nil {
		return nil, nil, nil, fmt.Errorf("wz_verify: failed F(n+1,k)/F(n,k): %w", err)
	}
	fkRatio, err := wzShiftRatioExpr(FExpr, kVar)
	if err != nil {
		return nil, nil, nil, fmt.Errorf("wz_verify: failed F(n,k+1)/F(n,k): %w", err)
	}
	certShift, err := algorithmHyperShiftRationalFunc(cert, kVar, 1)
	if err != nil {
		return nil, nil, nil, fmt.Errorf("wz_verify: failed shifting certificate in %s: %w", kVar, err)
	}
	residual := fnRatio.Sub(rationalOne).Sub(certShift.Mul(fkRatio)).Add(cert).Simplify()
	return residual, fnRatio, fkRatio, nil
}

func wzShiftRatioExpr(expr ast.Expr, variable string) (*RationalFunc, error) {
	switch e := expr.(type) {
	case *ast.NumberLiteral, *ast.ComplexLiteral:
		return rationalOne, nil
	case *ast.Symbol:
		if e.Name != variable {
			return rationalOne, nil
		}
		return NewRationalFunc(NewPolyVar(variable).Add(polyOne), NewPolyVar(variable)).Simplify(), nil
	case *ast.UnaryExpr:
		return wzShiftRatioExpr(e.Expr, variable)
	case *ast.BinaryExpr:
		switch e.Op {
		case ast.BinaryMul:
			l, err := wzShiftRatioExpr(e.Left, variable)
			if err != nil {
				return nil, err
			}
			r, err := wzShiftRatioExpr(e.Right, variable)
			if err != nil {
				return nil, err
			}
			return l.Mul(r).Simplify(), nil
		case ast.BinaryDiv:
			l, err := wzShiftRatioExpr(e.Left, variable)
			if err != nil {
				return nil, err
			}
			r, err := wzShiftRatioExpr(e.Right, variable)
			if err != nil {
				return nil, err
			}
			return l.Div(r).Simplify(), nil
		case ast.BinaryPow:
			if lit, ok := e.Right.(*ast.NumberLiteral); ok && lit.Value != nil && lit.Value.IsInt() {
				baseRatio, err := wzShiftRatioExpr(e.Left, variable)
				if err != nil {
					return nil, err
				}
				return rationalFuncPow(baseRatio, int(lit.Value.Num().Int64())).Simplify(), nil
			}
			if base, _, err := parseStandaloneRational(ast.Format(e.Left), variable); err == nil && base != nil && !rationalFuncDependsOnVar(base, variable) {
				delta, ok := wzExprShiftDelta(e.Right, variable)
				if ok {
					return rationalFuncPow(base, delta).Simplify(), nil
				}
			}
		}
	case *ast.CallExpr:
		name := strings.ToLower(strings.TrimSpace(e.Callee.Name))
		switch name {
		case "binomial", "binom", "choose":
			if len(e.Args) == 2 {
				return wzBinomialShiftRatio(e.Args[0], e.Args[1], variable)
			}
		case "factorial":
			if len(e.Args) == 1 {
				delta, ok := wzExprShiftDelta(e.Args[0], variable)
				if !ok {
					return nil, fmt.Errorf("unsupported factorial shift in %s", ast.Format(e))
				}
				argRF, _, err := parseStandaloneRational(ast.Format(e.Args[0]), variable)
				if err != nil {
					return nil, err
				}
				return wzFactorialShiftRatio(argRF, delta), nil
			}
		}
	}
	ratio, ok := wzRationalShiftRatioFallback(expr, variable)
	if !ok {
		return nil, fmt.Errorf("unsupported hypergeometric factor %q", ast.Format(expr))
	}
	return ratio, nil
}

func wzRationalShiftRatioFallback(expr ast.Expr, variable string) (*RationalFunc, bool) {
	rf, _, err := parseStandaloneRational(ast.Format(expr), variable)
	if err != nil || rf == nil || rf.IsZero() {
		return nil, false
	}
	shifted, err := algorithmHyperShiftRationalFunc(rf, variable, 1)
	if err != nil {
		return nil, false
	}
	return shifted.Div(rf).Simplify(), true
}

func wzBinomialShiftRatio(top, bottom ast.Expr, variable string) (*RationalFunc, error) {
	topRF, _, err := parseStandaloneRational(ast.Format(top), variable)
	if err != nil {
		return nil, err
	}
	bottomRF, _, err := parseStandaloneRational(ast.Format(bottom), variable)
	if err != nil {
		return nil, err
	}
	dTop, ok := wzExprShiftDelta(top, variable)
	if !ok {
		return nil, fmt.Errorf("unsupported binomial top shift in %s", ast.Format(top))
	}
	dBottom, ok := wzExprShiftDelta(bottom, variable)
	if !ok {
		return nil, fmt.Errorf("unsupported binomial bottom shift in %s", ast.Format(bottom))
	}
	topPart := wzFactorialShiftRatio(topRF, dTop)
	bottomPart := wzFactorialShiftRatio(bottomRF, dBottom)
	complement := topRF.Sub(bottomRF).Simplify()
	complementPart := wzFactorialShiftRatio(complement, dTop-dBottom)
	return topPart.Div(bottomPart).Div(complementPart).Simplify(), nil
}

func wzExprShiftDelta(expr ast.Expr, variable string) (int, bool) {
	rf, _, err := parseStandaloneRational(ast.Format(expr), variable)
	if err != nil || rf == nil {
		return 0, false
	}
	shifted, err := algorithmHyperShiftRationalFunc(rf, variable, 1)
	if err != nil {
		return 0, false
	}
	diff := shifted.Sub(rf).Simplify()
	rat, ok := algorithmHyperConstantRat(diff)
	if !ok || !rat.IsInt() {
		return 0, false
	}
	if !rat.Num().IsInt64() {
		return 0, false
	}
	return int(rat.Num().Int64()), true
}

func wzFactorialShiftRatio(arg *RationalFunc, delta int) *RationalFunc {
	if delta == 0 {
		return rationalOne
	}
	out := rationalOne
	if delta > 0 {
		for h := 1; h <= delta; h++ {
			out = out.Mul(arg.Add(NewRationalConst(big.NewRat(int64(h), 1)))).Simplify()
		}
		return out
	}
	for h := 0; h < -delta; h++ {
		out = out.Div(arg.Sub(NewRationalConst(big.NewRat(int64(h), 1)))).Simplify()
	}
	return out
}
