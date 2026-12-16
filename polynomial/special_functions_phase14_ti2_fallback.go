package polynomial

import (
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

const maxTi2Phase14Candidates = 8

type ti2Phase14Candidate struct {
	// logArg is the argument of log(u), e.g. "x" for log(x)/(1+x^2)
	logArg string
	// denomA2 is the a² in (a²+u²); empty string for a=1 case (denom = 1+u²)
	denomA string
	key    string
}

// tryTi2Phase14FallbackFromLogQuadraticObstruction handles non-elementary integrals
// of the "logarithm over irreducible quadratic" family using the Ti₂ inverse tangent
// integral:
//
//	Ti_2(x) = ∫₀ˣ arctan(t)/t dt
//
// Key identities (derived from Special Techniques §5.5, eq. 5.51; integration by parts):
//
//	d/dx[log(x)·arctan(x) - Ti_2(x)] = log(x)/(1+x²)
//	d/dx[Ti_2(x)]                      = arctan(x)/x
//
// More generally for affine u = c·x:
//
//	∫ log(u) / (1+u²) du = log(u)·arctan(u) - Ti_2(u)
//	∫ arctan(u) / u  du  = Ti_2(u)
//
// Source:
// - Special Techniques for Solving Integrals, Boyadzhiev §5.5 eq.(5.51)
// - Bronstein §5 (non-elementary primitives, Ti₂ as a Liouvillian function)
func tryTi2Phase14FallbackFromLogQuadraticObstruction(integrand, variable string, builder *FieldBuilder, result *IntegrationResult, trigRational string) (string, bool) {
	if result == nil || result.IsElementary {
		return "", false
	}
	if builder == nil || builder.Field == nil || builder.Field.DerivOp == nil {
		return "", false
	}

	parsed, errs := parser.Parse(integrand)
	if len(errs) > 0 || parsed == nil {
		return "", false
	}
	normalized := normalizeForVerification(parsed, variable)

	// Collect candidates from the integrand structure.
	candidates := collectTi2Phase14Candidates(normalized, variable)
	if len(candidates) == 0 {
		return "", false
	}

	baseResult := *result
	baseResult.IsElementary = true
	baseRaw := strings.TrimSpace(FormatIntegrationResult(&baseResult, variable))
	if baseRaw == "Non-elementary integral" {
		baseRaw = ""
	}

	for _, cand := range candidates {
		cores := buildTi2Phase14CoreTerms(cand)
		for _, core := range cores {
			scale, scaleField, ok := inferSiCiPhase5ConstantScale(integrand, variable, core)
			if !ok || scale == nil || scale.IsZero() || scaleField == nil {
				continue
			}
			scaleStr := formatPhase5ConstantScale(scale, scaleField)
			specialTerm := formatSpecialTermWithScale("("+core+")", scaleStr)
			if strings.TrimSpace(specialTerm) == "" {
				continue
			}

			termSets := [][]string{{specialTerm}}
			if baseRaw != "" && baseRaw != "0" {
				termSets = append(termSets, []string{baseRaw, specialTerm})
			}

			for _, terms := range termSets {
				candidateRaw := joinSignedTerms(terms)
				formatted := FinalizeOutput(candidateRaw, OutputFinalizeOptions{
					Variable:                      variable,
					Builder:                       builder,
					VarSubstitutions:              result.VarSubstitutions,
					TrigArg:                       result.TrigArg,
					TrigRational:                  trigRational,
					ApplyLegacyTrigSimplification: true,
				})
				if formatted == "" || formatted == "0" || formatted == "Non-elementary integral" {
					continue
				}
				if containsExposedInternalVar(formatted, variable) {
					continue
				}
				ver := VerifyByDifferentiation(integrand, formatted, variable)
				// Advisory gate (Ferratica-m3xp8): a skipped verification still accepts; not labelled verified.
				if ver.AcceptsUncertified() {
					return formatted, true
				}
			}
		}
	}
	return "", false
}

// buildTi2Phase14CoreTerms generates antiderivative candidate cores for a Ti₂ candidate.
//
// For log(u)/(1+u²):
//   - core1 = "log(u)*arctan(u) - Ti_2(u)"
//
// For log(u)/(a²+u²):
//   - core1 = "log(u)*arctan(u/a)/a - Ti_2(u/a)/a"
//
// For arctan(u)/u:
//   - core = "Ti_2(u)"
func buildTi2Phase14CoreTerms(cand ti2Phase14Candidate) []string {
	u := cand.logArg
	a := cand.denomA

	var cores []string

	if a == "" || a == "1" {
		// Standard form: ∫ log(u)/(1+u²) du = log(u)·arctan(u) - Ti_2(u)
		cores = append(cores,
			"log("+u+")*arctan("+u+") - Ti_2("+u+")",
		)
		// Also try: ∫ arctan(u)/u du = Ti_2(u)
		cores = append(cores, "Ti_2("+u+")")
	} else {
		// General form: ∫ log(u)/(a²+u²) du = log(u)·arctan(u/a)/a - Ti_2(u/a)/a
		uOvA := u + "/" + a
		cores = append(cores,
			"log("+u+")*arctan("+uOvA+")/"+a+" - Ti_2("+uOvA+")/"+a,
		)
		cores = append(cores, "Ti_2("+uOvA+")/"+a)
	}
	return cores
}

// collectTi2Phase14Candidates walks the integrand AST and collects candidate log arguments
// that appear in log(u)/(c+u²) patterns.
func collectTi2Phase14Candidates(expr ast.Expr, variable string) []ti2Phase14Candidate {
	out := make([]ti2Phase14Candidate, 0, 4)
	seen := make(map[string]bool)

	addCandidate := func(logArg ast.Expr, denomScalar string) {
		if logArg == nil || !exprDependsOnVariable(logArg, variable) {
			return
		}
		key := ast.FormatS(logArg) + "|" + denomScalar
		if seen[key] || len(out) >= maxTi2Phase14Candidates {
			return
		}
		seen[key] = true
		out = append(out, ti2Phase14Candidate{
			logArg: formatExpr(logArg),
			denomA: denomScalar,
			key:    key,
		})
	}

	// Also handle arctan(u)/u directly.
	addArcTanCandidate := func(arctanArg ast.Expr) {
		if arctanArg == nil || !exprDependsOnVariable(arctanArg, variable) {
			return
		}
		key := "arctan:" + ast.FormatS(arctanArg)
		if seen[key] || len(out) >= maxTi2Phase14Candidates {
			return
		}
		seen[key] = true
		out = append(out, ti2Phase14Candidate{
			logArg: formatExpr(arctanArg),
			denomA: "",
			key:    key,
		})
	}

	var visit func(ast.Expr)
	visit = func(node ast.Expr) {
		if node == nil || len(out) >= maxTi2Phase14Candidates {
			return
		}
		switch n := node.(type) {
		case *ast.UnaryExpr:
			visit(n.Expr)
		case *ast.BinaryExpr:
			// Look for log(u) / (a² + u²)
			if n.Op == ast.BinaryDiv {
				if logArg, denomA, ok := matchLogOverQuadratic(n.Left, n.Right, variable); ok {
					addCandidate(logArg, denomA)
				}
				// Also: numerator may be a product like log(u)*k / (a²+u²)
				if mul, ok := n.Left.(*ast.BinaryExpr); ok && mul.Op == ast.BinaryMul {
					if logArg, denomA, ok := matchLogOverQuadratic(mul.Left, n.Right, variable); ok {
						addCandidate(logArg, denomA)
					}
					if logArg, denomA, ok := matchLogOverQuadratic(mul.Right, n.Right, variable); ok {
						addCandidate(logArg, denomA)
					}
				}
				// arctan(u)/u pattern
				if arctanArg, ok := matchArctanOverArg(n.Left, n.Right, variable); ok {
					addArcTanCandidate(arctanArg)
				}
			}
			visit(n.Left)
			visit(n.Right)
		case *ast.CallExpr:
			for _, arg := range n.Args {
				visit(arg)
			}
		}
	}

	visit(expr)
	return out
}

// matchLogOverQuadratic checks if num is log(u) and den is (a²+u²) or equivalent,
// returning the log argument u and the constant a (empty string if a=1).
func matchLogOverQuadratic(num, den ast.Expr, variable string) (ast.Expr, string, bool) {
	logArg := extractLogArgOrNil(num)
	if logArg == nil || !exprDependsOnVariable(logArg, variable) {
		return nil, "", false
	}
	a, ok := matchQuadraticDenominator(den, logArg, variable)
	if !ok {
		return nil, "", false
	}
	return logArg, a, true
}

// matchQuadraticDenominator checks whether den is of the form (a² + u²) or (1 + u²)
// where u matches the given logArg and a is constant w.r.t. variable.
// Returns the string form of a (empty for a=1).
func matchQuadraticDenominator(den, u ast.Expr, variable string) (string, bool) {
	bin, ok := den.(*ast.BinaryExpr)
	if !ok || bin == nil {
		return "", false
	}
	if bin.Op != ast.BinaryAdd {
		return "", false
	}
	// Try: left = a² (const), right = u² or left = u², right = a²
	pairs := [][2]ast.Expr{{bin.Left, bin.Right}, {bin.Right, bin.Left}}
	for _, pair := range pairs {
		constPart, uPart := pair[0], pair[1]
		if !isConstantWrtVar(constPart, variable) {
			continue
		}
		if !exprMatchesPower2(uPart, u) {
			continue
		}
		// Determine a: if constPart is 1, a=1; else a = sqrt(constPart)
		if isNumberLiteralVal(constPart, 1) {
			return "", true // a=1, denominator = 1+u²
		}
		// a² = constPart  →  a = sqrt(constPart); use string form "sqrt(constPart)"
		// But for simple integers like 4, we can produce "2"
		if rat, ok2 := evalNumericRationalConstant(constPart); ok2 {
			n := rat.Num()
			d := rat.Denom()
			if n.Sign() > 0 && d.Int64() == 1 {
				// Check if n is a perfect square
				sq := isqrt(n.Int64())
				if sq*sq == n.Int64() {
					return formatInt64(sq), true
				}
			}
		}
		// Generic: use "sqrt(constExpr)"
		return "sqrt(" + formatExpr(constPart) + ")", true
	}
	return "", false
}

// exprMatchesPower2 checks if e is exactly u^2 where u matches the given reference.
func exprMatchesPower2(e, u ast.Expr) bool {
	bin, ok := e.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryPow {
		return false
	}
	if !isNumberLiteralVal(bin.Right, 2) {
		return false
	}
	return sameExprUpToSign(bin.Left, u)
}

// matchArctanOverArg checks if num = arctan(u) and den = u.
func matchArctanOverArg(num, den ast.Expr, variable string) (ast.Expr, bool) {
	call, ok := num.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return nil, false
	}
	name := strings.ToLower(call.Callee.Name)
	if name != "arctan" && name != "atan" {
		return nil, false
	}
	u := call.Args[0]
	if !exprDependsOnVariable(u, variable) {
		return nil, false
	}
	// den must match u up to formatting
	if ast.FormatS(den) != ast.FormatS(u) {
		return nil, false
	}
	return u, true
}

func sameExprUpToSign(a, b ast.Expr) bool {
	if a == nil || b == nil {
		return a == b
	}
	if ast.FormatS(a) == ast.FormatS(b) {
		return true
	}
	aCore := stripLeadingUnaryMinusExpr(a)
	bCore := stripLeadingUnaryMinusExpr(b)
	return ast.FormatS(aCore) == ast.FormatS(bCore)
}

func stripLeadingUnaryMinusExpr(e ast.Expr) ast.Expr {
	if e == nil {
		return nil
	}
	if u, ok := e.(*ast.UnaryExpr); ok && u.Op == ast.UnaryMinus {
		return stripLeadingUnaryMinusExpr(u.Expr)
	}
	return e
}

// extractLogArgOrNil extracts the argument of log(…), returning nil if not a log call.
func extractLogArgOrNil(e ast.Expr) ast.Expr {
	call, ok := e.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return nil
	}
	name := strings.ToLower(call.Callee.Name)
	if name != "log" && name != "ln" {
		return nil
	}
	return call.Args[0]
}

func isNumberLiteralVal(e ast.Expr, val int64) bool {
	lit, ok := e.(*ast.NumberLiteral)
	if !ok || lit == nil || lit.Value == nil {
		return false
	}
	return lit.Value.IsInt() && lit.Value.Num().Int64() == val && lit.Value.Denom().Int64() == 1
}

func isqrt(n int64) int64 {
	if n <= 0 {
		return 0
	}
	x := n
	for {
		x1 := (x + n/x) / 2
		if x1 >= x {
			return x
		}
		x = x1
	}
}

func formatInt64(n int64) string {
	if n < 0 {
		return "-" + formatInt64(-n)
	}
	// Simple decimal formatting without fmt dependency.
	if n == 0 {
		return "0"
	}
	digits := make([]byte, 0, 20)
	for n > 0 {
		digits = append([]byte{byte('0' + n%10)}, digits...)
		n /= 10
	}
	return string(digits)
}
