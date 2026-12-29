package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math/big"
	"strings"
)

// SpecialODEFamilyString returns source-backed metadata for advanced second-
// order special ODE families that are too broad for elementary dsolve.
func SpecialODEFamilyString(name string) (string, error) {
	switch normalizeSpecialODEKey(name) {
	case "hypergeometric", "gauss_hypergeometric", "2f1":
		return strings.Join([]string{
			"family = Gauss hypergeometric differential equation",
			"standard_form = z*(1-z)*w'' + (c-(a+b+1)*z)*w' - a*b*w = 0",
			"canonical_solution_at_0 = Hypergeometric2F1(a,b,c,z)",
			"second_solution_at_0 = z^(1-c)*Hypergeometric2F1(a-c+1,b-c+1,2-c,z), when c is not an integer resonance",
			"singularities = regular singular points at z=0, z=1, and z=infinity",
			"exponent_pairs = {0,1-c}, {0,c-a-b}, {a,b}",
			"source = NIST DLMF, Equations 15.10.1-15.10.3",
		}, "\n"), nil
	case "parabolic_cylinder", "paraboliccylinder", "pcf", "weber":
		return strings.Join([]string{
			"family = Parabolic cylinder differential equation",
			"standard_form_u_v = w'' - (z^2/4 + a)*w = 0",
			"canonical_solution_basis_u_v = [ParabolicCylinderU(a,z), ParabolicCylinderV(a,z)]",
			"standard_form_d = w'' + (nu + 1/2 - z^2/4)*w = 0",
			"canonical_solution_d = ParabolicCylinderD(nu,z)=ParabolicCylinderU(-1/2-nu,z)",
			"standard_form_w = w'' + (z^2/4 - a)*w = 0",
			"canonical_solution_basis_w = [ParabolicCylinderW(a,z), ParabolicCylinderW(a,-z)]",
			"source = NIST DLMF, Equations 12.2.2-12.2.5 and 12.14.1",
		}, "\n"), nil
	case "struve", "modified_struve", "struve_lommel":
		return strings.Join([]string{
			"family = Struve and modified Struve inhomogeneous Bessel equations",
			"struve_equation = w'' + (1/z)*w' + (1 - nu^2/z^2)*w = (z/2)^(nu-1)/(sqrt(pi)*Gamma(nu+1/2))",
			"struve_particular_solutions = StruveH(nu,z), StruveK(nu,z)",
			"modified_struve_equation = w'' + (1/z)*w' - (1 + nu^2/z^2)*w = (z/2)^(nu-1)/(sqrt(pi)*Gamma(nu+1/2))",
			"modified_particular_solutions = ModifiedStruveL(nu,z), ModifiedStruveM(nu,z)",
			"connections = StruveK=StruveH-BesselY; ModifiedStruveM=ModifiedStruveL-BesselI",
			"source = NIST DLMF, Equations 11.2.7-11.2.10",
		}, "\n"), nil
	case "lommel":
		return strings.Join([]string{
			"family = Lommel inhomogeneous Bessel equation",
			"standard_form = w'' + (1/z)*w' + (1 - nu^2/z^2)*w = z^(mu-1)",
			"canonical_particular_solution = LommelSmallS(mu,nu,z)",
			"all_parameter_solution = LommelBigS(mu,nu,z) with limiting forms at odd-negative resonances",
			"general_solution = LommelSmallS(mu,nu,z) + A*BesselJ(nu,z) + B*BesselY(nu,z)",
			"source = NIST DLMF, Equations 11.9.1-11.9.5",
		}, "\n"), nil
	case "anger_weber", "anger", "weber_anger":
		return strings.Join([]string{
			"family = Anger-Weber inhomogeneous Bessel equations",
			"anger_equation = w'' + (1/z)*w' + (1 - nu^2/z^2)*w = ((z-nu)/(pi*z^2))*sin(pi*nu)",
			"weber_equation = w'' + (1/z)*w' + (1 - nu^2/z^2)*w = -(z+nu+(z-nu)*cos(pi*nu))/(pi*z^2)",
			"particular_solutions = AngerJ(nu,z), WeberE(nu,z)",
			"associated_function = AssociatedAngerWeberA(nu,z) links AngerJ to BesselJ and WeberE to BesselY",
			"source = NIST DLMF, Equations 11.10.1-11.10.17",
		}, "\n"), nil
	case "mathieu":
		return strings.Join([]string{
			"family = Mathieu equation",
			"standard_form = w'' + (a - 2*q*cos(2*z))*w = 0",
			"basic_solution_basis = MathieuC(a,q,z), MathieuS(a,q,z) with initial matrix [[1,0],[0,1]] at z=0",
			"integer_eigenfunctions = ce_n(z,q), se_n(z,q) only when a is the characteristic value a_n(q) or b_n(q)",
			"floquet_form = w(z+pi)=exp(pi*i*nu)*w(z), with cos(pi*nu)=w_I(pi;a,q)",
			"source = NIST DLMF, Chapter 28, Equations 28.2.1, 28.2.5, 28.2.14-28.2.24",
		}, "\n"), nil
	case "modified_mathieu":
		return strings.Join([]string{
			"family = modified Mathieu equation",
			"standard_form = w'' - (a - 2*q*cosh(2*z))*w = 0",
			"canonical_basis = ModifiedMathieuC(a,q,z), ModifiedMathieuS(a,q,z)",
			"radial_functions = Mc_n^(j)(z,h), Ms_n^(j)(z,h), j=1,2,3,4, after eigenvalue specialization",
			"source = NIST DLMF, Chapter 28, Sections 28.20-28.28",
		}, "\n"), nil
	case "hill":
		return strings.Join([]string{
			"family = Hill equation",
			"standard_form = w'' + theta(z)*w = 0, theta(z+pi)=theta(z)",
			"mathieu_subfamily = theta(z)=a-2*q*cos(2*z)",
			"solution_policy = classify only unless a supported named subfamily is detected; generic Hill characteristic data is not fabricated",
			"source = NIST DLMF, Chapter 28, Sections 28.29-28.31",
		}, "\n"), nil
	case "spheroidal":
		return strings.Join([]string{
			"family = spheroidal wave equation",
			"standard_form = d/dz((1-z^2)*w') + (lambda + gamma^2*(1-z^2) - mu^2/(1-z^2))*w = 0",
			"expanded_form = (1-z^2)*w'' - 2*z*w' + (lambda + gamma^2*(1-z^2) - mu^2/(1-z^2))*w = 0",
			"angular_eigenfunctions = Ps_n^m(x,gamma^2), Qs_n^m(x,gamma^2) when mu=m and lambda=lambda_n^m(gamma^2)",
			"special_cases = gamma=0 reduces to associated Legendre; mu^2=1/4 in Liouville normal form reduces to Mathieu",
			"source = NIST DLMF, Chapter 30, Equations 30.2.1-30.4.8",
		}, "\n"), nil
	case "heun":
		return strings.Join([]string{
			"family = general Heun equation",
			"standard_form = w'' + (gamma/z + delta/(z-1) + epsilon/(z-a))*w' + (alpha*beta*z - q)/(z*(z-1)*(z-a))*w = 0",
			"constraint = alpha + beta + 1 = gamma + delta + epsilon",
			"local_solution_at_0 = HeunG(a,q,alpha,beta,gamma,delta,z), normalized to value 1 at z=0",
			"second_local_solution = z^(1-gamma)*HeunG(a,q+(a*delta+epsilon)*(1-gamma), alpha+1-gamma, beta+1-gamma, 2-gamma, delta, z), unless gamma is an integer resonance",
			"polynomial_case = alpha=-n and accessory q is an eigenvalue of the finite tridiagonal matrix",
			"source = NIST DLMF, Chapter 31, Equations 31.2.1, 31.3.1-31.3.5, 31.5.1-31.5.2",
		}, "\n"), nil
	case "confluent_heun":
		return strings.Join([]string{
			"family = confluent Heun equations",
			"origin = confluence of singularities in the general Heun equation",
			"forms = confluent, biconfluent, double-confluent, and triconfluent Heun families",
			"solution_policy = metadata only until exact confluence-specific parameter normalization is implemented",
			"source = NIST DLMF, Chapter 31, Section 31.12",
		}, "\n"), nil
	default:
		return "", fmt.Errorf("unsupported special ODE family %q", name)
	}
}

// dsolveTrySpecialSecondOrder classifies a homogeneous second-order linear ODE into a named
// special-function family by EXACT structural matching of its coefficient ASTs (see
// special_ode_classifier.go). A family that does not match exactly declines, and dsolve then
// falls through to its generic output. Ferratica-3hnn0: the previous classifier matched
// substrings of the printed text, so "tan" (it contains an "a") made x^2*tan(x) a parabolic
// cylinder equation and any sin or cos made an equation a Hill equation.
func dsolveTrySpecialSecondOrder(ctx dsolveContext, part dsolveLinearComponent, classifyOnly bool) (string, bool) {
	if !symbolicIsZero(dsolveFreeText(part, ctx.Variable)) {
		return "", false
	}
	v := ctx.Variable
	al := specialODEAlg{variable: v}
	a2 := odeExprOrZero(part.coeffs[2])
	a1 := odeExprOrZero(part.coeffs[1])
	a0 := odeExprOrZero(part.coeffs[0])

	// Constant coefficients are never a special-function family (sin(1) is a constant).
	if !containsVariable(a2, v) && !containsVariable(a1, v) && !containsVariable(a0, v) {
		return dsolveFormatSymbolicConstantCoefficient(ctx, al, a2, a1, a0, classifyOnly)
	}

	if m, ok := specialODEMatchHeun(al, a2, a1, a0, v); ok {
		return dsolveFormatHeun(ctx, m, classifyOnly), true
	}

	if al.Zero(ast.Format(a1)) {
		if m, ok := specialODEMatchParabolic(al, a2, a0, v); ok {
			// Where a or -a is an odd multiple of 1/2 (12.7.1-12.7.7) the solutions are elementary, with an error function.
			if m.UV && !classifyOnly {
				if out, _, _, ok := dsolveSolveLiouvillian(ctx, part, false); ok {
					return out, true
				}
			}
			if !m.UV {
				if out, ok := dsolveSolveBessel(ctx, part, classifyOnly); ok { // y'' + k*x^2*y = 0
					return out, true
				}
			}
			return dsolveFormatParabolicCylinder(ctx, al, a2, a0, m, classifyOnly), true
		}
		if m, ok := specialODEMatchMathieu(al, a2, a0, v, true); ok {
			return dsolveFormatMathieu(ctx, a2, a0, m, classifyOnly), true
		}
		if m, ok := specialODEMatchMathieu(al, a2, a0, v, false); ok {
			return dsolveFormatMathieu(ctx, a2, a0, m, classifyOnly), true
		}
		if omega, ok := specialODEMatchHill(al, a2, a0, v); ok {
			return dsolveFormatHill(ctx, al, a2, a0, omega), true
		}
	}

	if m, ok := specialODEMatchSpheroidal(al, a2, a1, a0, v); ok {
		return dsolveFormatSpheroidal(ctx, al, a2, a1, a0, m, classifyOnly), true
	}
	if m, ok := specialODEMatchGauss(al, a2, a1, a0, v); ok {
		return dsolveFormatGaussHypergeometric(ctx, al, m, classifyOnly), true
	}
	return "", false
}

// specialODECharacteristicText prints a2*r^2 + a1*r + a0 without simplifying the coefficients.
func specialODECharacteristicText(t2, t1, t0 string) string {
	term := func(c, mono string) string {
		switch c {
		case "0":
			return ""
		case "1":
			return mono
		case "-1":
			return "-" + mono
		}
		return specialODEWrapFactor(c) + "*" + mono
	}
	out := term(t2, "r^2")
	out = specialODEAddText(out, term(t1, "r"))
	out = specialODEAddText(out, t0)
	if out == "" {
		return "0"
	}
	return out
}

// specialODEIMul prints (-i)*a (negative) or i*a for the text a.
func specialODEIMul(a string, negative bool) string {
	a = strings.TrimSpace(a)
	body := a
	if strings.HasPrefix(a, "-") && !specialODEHasTopLevelSign(a[1:]) {
		body = a[1:]
		negative = !negative
	}
	out := "i*" + specialODEWrapFactor(body)
	if negative {
		out = "-" + out
	}
	return out
}

// specialODEAuxName returns base, extended with underscores until it collides with neither
// the independent/dependent variable nor any symbol of the given expressions.
func specialODEAuxName(ctx dsolveContext, base string, exprs ...ast.Expr) string {
	name := base
	for {
		clash := name == ctx.Variable || name == ctx.DepName
		for _, e := range exprs {
			if containsSymbolName(e, name) {
				clash = true
			}
		}
		if !clash {
			return name
		}
		name += "_"
	}
}

// dsolveFormatSymbolicConstantCoefficient solves a2*y” + a1*y' + a0*y = 0 when the three
// coefficients are free of the variable but not all exact rationals (so the rational solver
// declined), e.g. y” + sin(1)*y = 0 or y” + a*y = 0. The characteristic roots are
// r = (-a1 +- sqrt(a1^2 - 4 a2 a0))/(2 a2); exp(r x) solves the equation because
// a2 r^2 + a1 r + a0 = 0 (algebra over the constant field, no derivative rule needed).
func dsolveFormatSymbolicConstantCoefficient(ctx dsolveContext, al specialODEAlg, a2, a1, a0 ast.Expr, classifyOnly bool) (string, bool) {
	t2 := al.S(ast.Format(a2))
	t1 := al.S(ast.Format(a1))
	t0 := al.S(ast.Format(a0))
	if al.Zero(t2) {
		return "", false
	}
	v := ctx.Variable
	var basis []string
	condition := "a2 != 0 and discriminant != 0"
	switch {
	case al.Zero(t1) && al.Zero(t0):
		basis = []string{"1", v}
		condition = "a2 != 0"
	case al.Zero(t1):
		// y'' + k y = 0 with k = a0/a2: cos(sqrt(k) x), sin(sqrt(k) x), valid for every complex k != 0.
		k := al.S("(" + t0 + ")/(" + t2 + ")")
		if assumedSign(k) == dfNeg {
			// k < 0 under the assumptions: exp(+-sqrt(-k) x) are real.
			w := specialODEWrapFactor(RewriteUnderAssumptions("sqrt(" + al.S("-("+k+")") + ")"))
			basis = []string{"exp(" + w + "*" + v + ")", "exp(-" + w + "*" + v + ")"}
		} else {
			w := specialODEWrapFactor(RewriteUnderAssumptions("sqrt(" + k + ")"))
			basis = []string{"cos(" + w + "*" + v + ")", "sin(" + w + "*" + v + ")"}
		}
		condition = "a2 != 0 and a0 != 0"
	default:
		disc := al.S("(" + t1 + ")^2-4*(" + t2 + ")*(" + t0 + ")")
		den := "2*" + specialODEWrap(t2)
		if al.Zero(disc) {
			r := al.S("-(" + t1 + ")/(2*(" + t2 + "))")
			e := dsolveExpRootExpr(r, v)
			basis = []string{e, v + "*" + e}
			condition = "a2 != 0"
		} else if assumedSign(disc) == dfNeg {
			// Complex roots under the assumptions: exp(alpha x) cos(beta x), exp(alpha x) sin(beta x).
			carrier := dsolveExpRootExpr(al.S("-("+t1+")/(2*("+t2+"))"), v)
			beta := specialODEWrapFactor(RewriteUnderAssumptions("sqrt(" + al.S("-("+disc+")") + ")/(" + den + ")"))
			basis = []string{carrier + "*cos(" + beta + "*" + v + ")", carrier + "*sin(" + beta + "*" + v + ")"}
		} else {
			root := RewriteUnderAssumptions("sqrt(" + disc + ")")
			r1 := "(" + specialODENegText(t1) + " + " + root + ")/(" + den + ")"
			r2 := "(" + specialODENegText(t1) + " - " + root + ")/(" + den + ")"
			basis = []string{dsolveExpRootExpr(r1, v), dsolveExpRootExpr(r2, v)}
		}
	}
	fields := []string{
		"type = constant_coefficient_linear",
		"order = 2",
		"linear = true",
		"characteristic = " + specialODECharacteristicText(t2, t1, t0),
		"forcing = 0",
		"genericity = the basis requires " + condition + "; other parameter values need a separate basis",
	}
	if classifyOnly {
		fields = append(fields, "solution = not_requested")
		return formatBlumFields(fields...), true
	}
	hom := dsolveLinearCombinationBasis(basis)
	fields = append(fields,
		"homogeneous_basis = "+formatStringList(basis),
		"homogeneous_solution = "+hom,
		"general_solution = "+ctx.DepName+" = "+hom,
	)
	return formatBlumFields(fields...), true
}

func dsolveFormatGaussHypergeometric(ctx dsolveContext, al specialODEAlg, m *specialODEGauss, classifyOnly bool) string {
	v := ctx.Variable
	w := specialODEAuxName(ctx, "w")
	first := "Hypergeometric2F1(" + m.A + "," + m.B + "," + m.C + "," + v + ")"
	a1 := al.S("(" + m.A + ")-(" + m.C + ")+1")
	b1 := al.S("(" + m.B + ")-(" + m.C + ")+1")
	c2 := al.S("2-(" + m.C + ")")
	expo := al.S("1-(" + m.C + ")")
	secondPower := v + "^(" + expo + ")"
	second := secondPower + "*Hypergeometric2F1(" + a1 + "," + b1 + "," + c2 + "," + v + ")"
	fields := []string{
		"type = gauss_hypergeometric",
		"order = 2",
		"linear = true",
		"canonical_equation = " + v + "*(1-" + v + ")*" + w + "'' + (" + specialODEAddText(m.C, "-"+specialODEWrapFactor(m.E)+"*"+v) + ")*" + w + "' - " + specialODEWrapFactor(m.F) + "*" + w + " = 0",
		"matched_form = z*(1-z)*w'' + (c-(a+b+1)*z)*w' - a*b*w = 0 with a + b + 1 = " + m.E + ", a*b = " + m.F + " (DLMF 15.10.1)",
		"parameters = a = " + m.A + ", b = " + m.B + ", c = " + m.C,
		"singularities = regular singular points at 0, 1, and infinity",
		"exponent_pairs = {0,1-c}, {0,c-a-b}, {a,b}",
		"source = NIST DLMF 15.10.1-15.10.3",
	}
	if classifyOnly {
		fields = append(fields,
			"canonical_solution_basis = ["+first+", "+second+"]",
			"solution = not_requested",
		)
		return formatBlumFields(fields...)
	}
	basis := []string{first, second}
	if c, ok := specialODERat(m.C); ok && c.IsInt() {
		found, conditions, ok := gaussSolutionBasis(al, m.A, m.B, c, v, func(pair []string) bool { return dsolveVerifiedBasis(ctx, pair) })
		if !ok {
			return formatBlumFields(append(fields, "solution = unsupported",
				"reason = c = "+m.C+" is an integer, and no second independent solution was confirmed")...)
		}
		basis = found
		if len(conditions) > 0 {
			fields = append(fields, "valid_where = "+strings.Join(conditions, " and "))
		}
	} else if !ok && specialODEHasSymbols(m.C) {
		fields = append(fields, "valid_where = "+m.C+" is not an integer")
	}
	fields = append(fields,
		"general_solution = "+ctx.DepName+" = "+dsolveConst+"*"+basis[0]+" + "+dsolveConstTwo+"*"+basis[1],
		"status = formal_special_function_solution",
	)
	return formatBlumFields(fields...)
}

func dsolveFormatParabolicCylinder(ctx dsolveContext, al specialODEAlg, a2, a0 ast.Expr, m *specialODEParabolic, classifyOnly bool) string {
	v := ctx.Variable
	z := specialODEAuxName(ctx, "z", a2, a0)
	w := specialODEAuxName(ctx, "w", a2, a0)
	var equation, sol1, sol2, source string
	var extra []string
	if m.UV {
		equation = w + "'' - (" + specialODEAddText(z+"^2/4", m.A) + ")*" + w + " = 0"
		sol1 = "ParabolicCylinderU(" + m.A + "," + m.Z + ")"
		sol2 = "ParabolicCylinderV(" + m.A + "," + m.Z + ")"
		source = "NIST DLMF 12.2.1, 12.2.2, 12.2.5, 12.14.1"
	} else {
		equation = w + "'' + (" + specialODEAddText(z+"^2/4", specialODENegText(m.A)) + ")*" + w + " = 0"
		sol1 = "ParabolicCylinderW(" + m.A + "," + m.Z + ")"
		negZ := "-" + m.Z
		if specialODEHasTopLevelSign(m.Z) {
			negZ = "-(" + m.Z + ")"
		}
		sol2 = "ParabolicCylinderW(" + m.A + "," + negZ + ")"
		source = "NIST DLMF 12.2.1, 12.2.3, 12.14.1"
		// W(a,x) is a real-variable function (DLMF 12.14: a and x real). Substituting
		// z -> exp(+-i*pi/4) z in 12.2.2 gives solutions of 12.2.3 that are valid for complex data:
		// U(-i a, e^(i pi/4) z) and U(i a, e^(-i pi/4) z).
		extra = []string{
			"domain_caveat = ParabolicCylinderW(a,x) is defined for real a and real argument (DLMF 12.14)",
			"complex_parameter_basis = [ParabolicCylinderU(" + specialODEIMul(m.A, true) + ",exp(i*pi/4)*" + specialODEWrapFactor(m.Z) + "), ParabolicCylinderU(" + specialODEIMul(m.A, false) + ",exp(-i*pi/4)*" + specialODEWrapFactor(m.Z) + ")] (DLMF 12.2.2 with z -> exp(+-i*pi/4)*z)",
		}
	}
	fields := []string{
		"type = parabolic_cylinder",
		"order = 2",
		"linear = true",
		"normal_form = " + ctx.DepName + "'' + (" + m.Q + ")*" + ctx.DepName + " = 0",
		"canonical_equation = " + equation,
		"substitution = " + z + " = " + m.Z + ", " + ctx.DepName + "(" + v + ") = " + w + "(" + z + ")",
		"parameter_a = " + m.A,
		"source = " + source,
	}
	fields = append(fields, extra...)
	if m.UV {
		// DLMF 12.2.5: D_nu(z) = U(-1/2-nu, z), so U(a,z) = D_nu(z) with nu = -a - 1/2.
		fields = append(fields, "d_form = ParabolicCylinderU("+m.A+","+m.Z+") = ParabolicCylinderD(nu,"+m.Z+") with nu = "+al.S("-("+m.A+")-1/2")+" (DLMF 12.2.5)")
	}
	basis := "[" + sol1 + ", " + sol2 + "]"
	if classifyOnly {
		fields = append(fields, "canonical_solution_basis = "+basis, "solution = not_requested")
		return formatBlumFields(fields...)
	}
	fields = append(fields,
		"general_solution = "+ctx.DepName+" = "+dsolveConst+"*"+sol1+" + "+dsolveConstTwo+"*"+sol2,
		"status = formal_special_function_solution",
	)
	return formatBlumFields(fields...)
}

func dsolveFormatMathieu(ctx dsolveContext, a2, a0 ast.Expr, m *specialODEMathieu, classifyOnly bool) string {
	v := ctx.Variable
	z := v
	scaling := ""
	if m.Beta.Cmp(big.NewRat(1, 1)) != 0 {
		z = specialODEAuxName(ctx, "z", a2, a0)
		scaling = z + " = " + m.Z + ", " + ctx.DepName + "(" + v + ") = w(" + z + ")"
	}
	fn := "cos"
	prefix := ""
	if m.Modified {
		fn = "cosh"
		prefix = "Modified"
	}
	qTerm := "2*" + specialODEWrap(m.Q) + "*" + fn + "(2*" + z + ")"
	if m.Q == "1" {
		qTerm = "2*" + fn + "(2*" + z + ")"
	}
	inner := specialODEAddText(m.A, "-"+qTerm)
	if m.A == "0" {
		inner = "-" + qTerm
	}
	basis1 := prefix + "MathieuC(" + m.A + "," + m.Q + "," + m.Z + ")"
	basis2 := prefix + "MathieuS(" + m.A + "," + m.Q + "," + m.Z + ")"
	typeName, source, equation := "mathieu", "NIST DLMF 28.2.1 and 28.2.5", "w'' + ("+inner+")*w = 0"
	if m.Modified {
		typeName, source, equation = "modified_mathieu", "NIST DLMF Chapter 28, Sections 28.20-28.28 (28.20.1)", "w'' - ("+inner+")*w = 0"
	}
	fields := []string{
		"type = " + typeName,
		"order = 2",
		"linear = true",
		"normal_form = " + ctx.DepName + "'' + (" + m.Normal + ")*" + ctx.DepName + " = 0",
		"canonical_equation = " + equation,
	}
	if scaling != "" {
		fields = append(fields, "substitution = "+scaling)
	}
	if !m.Modified {
		fields = append(fields,
			"parameter_metadata = characteristic parameter a = "+m.A+"; elliptic parameter q = "+m.Q,
			"eigenvalue_caveat = ce_n/se_n require a=a_n(q) or a=b_n(q); arbitrary a uses the basic MathieuC/MathieuS basis",
		)
	} else {
		fields = append(fields, "parameter_metadata = characteristic parameter a = "+m.A+"; parameter q = "+m.Q)
	}
	fields = append(fields, "source = "+source)
	if classifyOnly {
		fields = append(fields, "canonical_solution_basis = ["+basis1+", "+basis2+"]", "solution = not_requested")
		return formatBlumFields(fields...)
	}
	fields = append(fields,
		"general_solution = "+ctx.DepName+" = "+dsolveConst+"*"+basis1+" + "+dsolveConstTwo+"*"+basis2,
		"status = formal_special_function_solution",
	)
	return formatBlumFields(fields...)
}

// specialODENormalFormText prints a0/a2 for the normal_form line.
func specialODENormalFormText(a2, a0 ast.Expr, variable string) string {
	if r, ok := specialODENumber(a2); ok && r.Cmp(big.NewRat(1, 1)) == 0 {
		return ast.Format(specialODEPrettyAST(a0))
	}
	return ast.Format(specialODEPrettyAST(ast.NewDiv(cloneExprAST(a0), cloneExprAST(a2))))
}

func dsolveFormatHill(ctx dsolveContext, al specialODEAlg, a2, a0 ast.Expr, omega *big.Rat) string {
	omegaX := ctx.Variable
	if omega.Cmp(big.NewRat(1, 1)) != 0 {
		omegaX = specialODEWrap(specialODERatText(omega)) + "*" + ctx.Variable
	}
	return formatBlumFields(
		"type = hill",
		"order = 2",
		"linear = true",
		"normal_form = "+ctx.DepName+"'' + ("+specialODENormalFormText(a2, a0, ctx.Variable)+")*"+ctx.DepName+" = 0",
		"canonical_equation = w'' + theta("+ctx.Variable+")*w = 0 with theta periodic",
		"theta_frequency = "+specialODERatText(omega)+" (theta is a trigonometric polynomial in sin/cos of integer multiples of "+omegaX+", so theta("+ctx.Variable+" + 2*pi/"+specialODEWrap(specialODERatText(omega))+") = theta("+ctx.Variable+"))",
		"solution = unsupported_general_hill",
		"reason = generic Hill characteristic exponents/eigenfunctions require separate spectral computation; no closed form is fabricated",
		"source = NIST DLMF Chapter 28, Sections 28.29-28.31",
	)
}

func dsolveFormatSpheroidal(ctx dsolveContext, al specialODEAlg, a2, a1, a0 ast.Expr, m *specialODESpheroidal, classifyOnly bool) string {
	v := ctx.Variable
	w := specialODEAuxName(ctx, "w")
	omx := "(1-" + v + "^2)"
	fields := []string{
		"type = spheroidal_wave",
		"order = 2",
		"linear = true",
		"expanded_form = (" + al.S(ast.Format(a2)) + ")*" + ctx.DepName + "'' + (" + al.S(ast.Format(a1)) + ")*" + ctx.DepName + "' + (" + ast.Format(specialODEPrettyAST(a0)) + ")*" + ctx.DepName + " = 0",
		"canonical_equation = d/d" + v + "(" + omx + "*" + w + "') + (" + m.Lambda + " + " + specialODEWrap(m.Gamma) + "^2*" + omx + " - " + specialODEWrap(m.Mu) + "^2/" + omx + ")*" + w + " = 0",
		"eigenvalue_caveat = angular Ps_n^m/Qs_n^m require mu=m and lambda=lambda_n^m(gamma^2)",
		"special_cases = gamma=0 reduces to associated Legendre",
		"source = NIST DLMF 30.2.1-30.4.8",
	}
	if classifyOnly {
		fields = append(fields, "canonical_solution_basis = [SpheroidalS1("+m.Lambda+","+m.Mu+","+m.Gamma+","+v+"), SpheroidalS2("+m.Lambda+","+m.Mu+","+m.Gamma+","+v+")]", "solution = not_requested")
		return formatBlumFields(fields...)
	}
	fields = append(fields,
		"general_solution = "+ctx.DepName+" = "+dsolveConst+"*SpheroidalS1("+m.Lambda+","+m.Mu+","+m.Gamma+","+v+") + "+dsolveConstTwo+"*SpheroidalS2("+m.Lambda+","+m.Mu+","+m.Gamma+","+v+")",
		"status = formal_special_function_solution",
	)
	return formatBlumFields(fields...)
}

func dsolveFormatHeun(ctx dsolveContext, m *specialODEHeun, classifyOnly bool) string {
	v := ctx.Variable
	w := specialODEAuxName(ctx, "w")
	g, d, e, a := specialODEWrap(m.Gamma), specialODEWrap(m.Delta), specialODEWrap(m.Epsilon), m.A
	xa := specialODEAddText(v, specialODENegText(a))
	basis := "HeunG(" + strings.Join([]string{a, m.Q, m.Alpha, m.Beta, m.Gamma, m.Delta, v}, ",") + ")"
	second := v + "^(1-" + g + ")*HeunG(" + strings.Join([]string{
		a,
		m.Q + "+(" + specialODEWrap(a) + "*" + d + "+" + e + ")*(1-" + g + ")",
		m.Alpha + "+1-" + g,
		m.Beta + "+1-" + g,
		"2-" + g,
		m.Delta,
		v,
	}, ",") + ")"
	fields := []string{
		"type = heun",
		"order = 2",
		"linear = true",
		"canonical_equation = " + w + "'' + (" + g + "/" + v + " + " + d + "/(" + v + "-1) + " + e + "/(" + xa + "))*" + w + "' + (" + m.Alpha + "*" + m.Beta + "*" + v + "-" + specialODEWrap(m.Q) + ")/(" + v + "*(" + v + "-1)*(" + xa + "))*" + w + " = 0",
		"parameter_constraint = epsilon = alpha + beta + 1 - gamma - delta",
	}
	if m.Fuchs == "satisfied" {
		fields = append(fields, "fuchs_relation = "+m.Alpha+" + "+m.Beta+" + 1 = "+m.Gamma+" + "+m.Delta+" + "+m.Epsilon+" holds exactly for the extracted parameters")
	} else {
		fields = append(fields, "fuchs_relation = alpha + beta + 1 = gamma + delta + epsilon, i.e. "+m.Alpha+" + "+m.Beta+" + 1 = "+m.Gamma+" + "+m.Delta+" + "+m.Epsilon+", is REQUIRED and is not implied by the input; HeunG solves the equation only where it holds")
	}
	fields = append(fields,
		"local_basis_caveat = second solution assumes gamma is not an integer resonance",
		"polynomial_caveat = Heun polynomials require alpha=-n and accessory q equal to a tridiagonal eigenvalue",
		"source = NIST DLMF 31.2.1, 31.3.1-31.3.5, 31.5.1-31.5.2",
	)
	if classifyOnly {
		fields = append(fields, "canonical_solution_basis = ["+basis+", "+second+"]", "solution = not_requested")
		return formatBlumFields(fields...)
	}
	fields = append(fields,
		"general_local_solution = "+ctx.DepName+" = "+dsolveConst+"*"+basis+" + "+dsolveConstTwo+"*"+second,
		"status = formal_local_special_function_solution",
	)
	return formatBlumFields(fields...)
}

func normalizeSpecialODEKey(s string) string {
	s = strings.ToLower(strings.Trim(strings.TrimSpace(s), `"'`))
	s = strings.ReplaceAll(s, "-", "_")
	s = strings.ReplaceAll(s, " ", "_")
	return s
}
