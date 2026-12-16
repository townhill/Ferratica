package polynomial

import (
	"fmt"
	"math/big"
	"sort"
	"strings"

	"ferratica/ast"
)

// Steps mode: the tower justification (Bronstein map D6, S2, S3; Ferratica-fhiar). The
// integration algorithm needs every generator to be a monomial over the generators before it, with
// no new constants (§5.2, printed p.134). The builder decides this with the Risch structure
// theorems, Corollary 9.3.1 (p.284, algorithm p.285) for logarithms and exponentials and
// Corollary 9.3.2(iv) (p.290) for tangents. Each decision is recorded here, with the linear system
// the builder solved and its solution or the absence of one. These functions record only when the
// field carries a step recorder (the derivation run); otherwise they return at once.

// recordIntegrandNormalization records the identity rewrites applied to the integrand before the
// tower is built (normalizeIntegrationServiceAST): not a book step, and labelled as such.
func recordIntegrandNormalization(rec *stepRecorder, before, after string) {
	if rec == nil || before == "" || after == "" || before == after {
		return
	}
	s := rec.Begin("tower.normalize", StepAlgorithm{Name: "Rewrites before the tower is built"})
	defer rec.End(s)
	s.Why = "identities such as exp(log f) = f, exp(a + b) = exp(a)*exp(b) and exp(r*log u) = u^r present the integrand " +
		"over fewer generators"
	s.Deviation = "not a step of the book: exact identity rewrites (on principal branches) made before the tower is built, " +
		"where the book would find the same dependencies with the structure theorems"
	s.AddInput("as written", FieldValue{Tower: before})
	s.AddOutput("rewritten", FieldValue{Tower: after})
}

// towerBasisLines lists the unknowns of (9.8)/(9.9): one per generator, with the derivative it
// contributes.
func towerBasisLines(terms []structureTheoremBasisTerm) string {
	if len(terms) == 0 {
		return "none: K = Q(x) has no generator yet"
	}
	parts := make([]string, 0, len(terms))
	for _, t := range terms {
		if t.ext == nil {
			continue
		}
		switch t.ext.Type {
		case ExtensionLog:
			parts = append(parts, fmt.Sprintf("D(%s) = %s", t.ext.Var, t.deriv))
		case ExtensionExp:
			parts = append(parts, fmt.Sprintf("D(%s)/%s = D(%s) = %s", t.ext.Var, t.ext.Var, t.primitive, t.deriv))
		default:
			parts = append(parts, fmt.Sprintf("D(%s) = %s", t.primitive, t.deriv))
		}
	}
	return strings.Join(parts, "; ")
}

// towerSolutionLine writes a solution r_i, one per nonzero coefficient.
func towerSolutionLine(terms []structureTheoremBasisTerm, coeffs []*RationalFunc) string {
	var parts []string
	for i, c := range coeffs {
		if c == nil || c.IsZero() || i >= len(terms) || terms[i].ext == nil {
			continue
		}
		parts = append(parts, fmt.Sprintf("r(%s) = %s", terms[i].ext.Var, c))
	}
	if len(parts) == 0 {
		return "all r_i = 0"
	}
	return strings.Join(parts, ", ")
}

// beginTowerStep opens a tower decision. The algorithm for logarithms and exponentials is on
// p.285; the tangent analogue follows Corollary 9.3.2 (pp.290-291).
func beginTowerStep(rec *stepRecorder, id, name string) *DerivationStep {
	box := "Bronstein p.285"
	if strings.HasPrefix(id, "tower.tan.") {
		box = "Bronstein pp.290-291"
	}
	return rec.Begin(id, StepAlgorithm{Name: name, Box: box})
}

// recordTowerExpOfLog records exp((p/q)·log f) = f^(p/q): b = (p/q)·log f is the solution r = p/q
// of (9.9) on log f, so exp(b)^q/f^p is a constant and exp(b) is not a new monomial; for q > 1 it
// is algebraic over K (adjoined as a radical when it is not already in K).
func recordTowerExpOfLog(df *DifferentialField, f *RationalFunc, p, q int, result *RationalFunc, adjoined bool) {
	rec := df.recorder()
	if rec == nil || f == nil {
		return
	}
	s := beginTowerStep(rec, "tower.exp.log", "Is a new exponential a monomial?")
	defer rec.End(s)
	s.Why = "the integrand contains exp(b) with b a rational multiple of a logarithm"
	s.Justify = Justification{
		Theorem: "Corollary 9.3.1(ii), p.284 (algorithm p.285)",
		Guarantees: "b = (p/q)·log f solves (9.9) with r = p/q, so exp(b)^q / f^p is a constant: exp(b) = f^(p/q) is " +
			"not a monomial, and for q > 1 it is algebraic over K",
	}
	s.AddInput("b", FieldValue{Tower: fmt.Sprintf("(%d/%d)*log(%s)", p, q, f)})
	s.AddWork("rational solution", fmt.Sprintf("r = %d/%d", p, q))
	how := "an element of K"
	if q > 1 && adjoined {
		how = "a radical, adjoined as an algebraic generator"
	}
	s.AddWork("exp(b) = f^(p/q)", how)
	s.AddOutput("exp(b)", FieldValue{Tower: fmt.Sprint(result)})
}

// recordTowerLogMonomial records the certificate for t = log(a) adjoined as a monomial: (9.8) has
// no rational solution. Called before the extension is appended, at the height the certificate was
// computed for.
func recordTowerLogMonomial(df *DifferentialField, varName string, operand *RationalFunc) {
	rec := df.recorder()
	if rec == nil || operand == nil {
		return
	}
	s := beginTowerStep(rec, "tower.log."+varName, "Is a new logarithm a monomial?")
	defer rec.End(s)
	s.Why = "the integrand contains log(a), and every generator must be a monomial with no new constants (§5.2, p.134)"
	s.Justify = Justification{
		Theorem: "Corollary 9.3.1(i), p.284, and Theorem 5.1.1, p.130",
		Guarantees: "Da/a is the derivative of an element of K iff (9.8) has a solution r_i in Q; when it has none, " +
			"t = log(a) is a monomial over K and Const(K(t)) = Const(K)",
	}
	s.AddInput("a", FieldValue{Tower: operand.String()})
	s.AddWork("(9.8) unknowns", towerBasisLines(buildStructureTheoremBasis(df)))
	s.AddWork("(9.8): Σ r_i·(those derivatives) = Da/a, with Da/a", df.DerivOp.DerivRationalFunc(operand).Div(operand).Simplify().String())
	s.AddWork("rational solutions", "none")
	s.AddOutput(varName, FieldValue{Tower: "log(" + operand.String() + "), a monomial"})
}

// recordTowerLogDependent records log(a) rewritten through the existing generators: (9.8) has the
// solution coeffs, so log(a) - v is a constant (Theorem 9.3.1).
func recordTowerLogDependent(df *DifferentialField, argRat, target *RationalFunc, terms []structureTheoremBasisTerm, coeffs []*RationalFunc, v, result *RationalFunc, how string) {
	rec := df.recorder()
	if rec == nil || argRat == nil {
		return
	}
	s := beginTowerStep(rec, "tower.log.dependent", "Is a new logarithm a monomial?")
	defer rec.End(s)
	s.Why = "the integrand contains log(a), and every generator must be a monomial with no new constants (§5.2, p.134)"
	s.Justify = Justification{
		Theorem:    "Corollary 9.3.1(i), p.284, and Theorem 9.3.1, p.283",
		Guarantees: "a solution r_i of (9.8) gives v = Σ r_i t_i + Σ r_i u_i in K with Dv = Da/a, so log(a) - v is a constant and log(a) is not a new monomial",
	}
	s.AddInput("a", FieldValue{Tower: argRat.String()})
	s.AddWork("(9.8) unknowns", towerBasisLines(terms))
	s.AddWork("(9.8): Σ r_i·(those derivatives) = Da/a, with Da/a", fmt.Sprint(target))
	s.AddWork("rational solution", towerSolutionLine(terms, coeffs))
	s.AddWork("v = Σ r_i t_i + Σ r_i u_i", fmt.Sprint(v))
	s.AddWork("log(a) - v", how)
	s.AddOutput("log(a)", FieldValue{Tower: fmt.Sprint(result)})
}

// recordTowerExpMonomial records t = exp(b) adjoined as a monomial: CheckExpDependency found no
// solution of (9.9).
func recordTowerExpMonomial(df *DifferentialField, varName string, operand *RationalFunc) {
	rec := df.recorder()
	if rec == nil || operand == nil {
		return
	}
	s := beginTowerStep(rec, "tower.exp."+varName, "Is a new exponential a monomial?")
	defer rec.End(s)
	s.Why = "the integrand contains exp(b), and every generator must be a monomial with no new constants (§5.2, p.134)"
	s.Justify = Justification{
		Theorem: "Corollary 9.3.1(ii), p.284, and Theorem 5.1.2, pp.130-131",
		Guarantees: "Db is the logarithmic derivative of a K-radical iff (9.9) has a solution r_i in Q; when it has none, " +
			"t = exp(b) is a monomial over K and Const(K(t)) = Const(K)",
	}
	s.AddInput("b", FieldValue{Tower: operand.String()})
	terms := expStructureBasis(df)
	if imaginaryUnitConstantVar(df) != "" {
		s.Justify.Theorem += "; with √−1 a constant, Lemma 9.3.3 cases 1c-1d, p.287"
		s.Justify.Guarantees += "; with √−1 a constant every arctangent t enters (9.9) as the logarithm 2i·t and every " +
			"tangent tan(a) as the exponential of 2i·a"
	}
	s.AddWork("(9.9) unknowns", towerBasisLines(terms))
	s.AddWork("(9.9): Σ r_i·(those derivatives) = Db, with Db", df.DerivOp.DerivRationalFunc(operand).Simplify().String())
	s.AddWork("rational solutions", "none")
	s.AddOutput(varName, FieldValue{Tower: "exp(" + operand.String() + "), a monomial"})
}

// recordTowerExpRewrite records exp(b) rewritten as a product of existing generators: (9.9) has an
// integer solution (tryRewriteExpWithStructure).
func recordTowerExpRewrite(df *DifferentialField, argRat, target *RationalFunc, terms []structureTheoremBasisTerm, coeffs []*RationalFunc, result *RationalFunc) {
	rec := df.recorder()
	if rec == nil || argRat == nil {
		return
	}
	s := beginTowerStep(rec, "tower.exp.rewrite", "Is a new exponential a monomial?")
	defer rec.End(s)
	s.Why = "the integrand contains exp(b), and every generator must be a monomial with no new constants (§5.2, p.134)"
	s.Justify = Justification{
		Theorem:    "Corollary 9.3.1(ii), p.284, and Theorem 9.3.1, p.283",
		Guarantees: "an integer solution r_i of (9.9) writes exp(b) as a constant times Π t_i^(r_i) (exponentials) times Π a_i^(r_i) (logarithms), an element of K",
	}
	for _, t := range terms {
		if t.imaginaryAngle {
			s.Justify.Theorem += "; Lemma 9.3.3 cases 1c-1d, p.287"
			s.Justify.Guarantees += "; an arctangent t = arctan(u) contributes ((1+i*u)/(1-i*u))^(r_i) = exp(2i·t)^(r_i) and a " +
				"tangent t = tan(a) contributes ((1+i*t)/(1-i*t))^(r_i) = exp(2i·a)^(r_i)"
			break
		}
	}
	s.AddInput("b", FieldValue{Tower: argRat.String()})
	s.AddWork("(9.9) unknowns", towerBasisLines(terms))
	s.AddWork("(9.9): Σ r_i·(those derivatives) = Db, with Db", fmt.Sprint(target))
	s.AddWork("rational solution", towerSolutionLine(terms, coeffs))
	s.AddOutput("exp(b)", FieldValue{Tower: fmt.Sprint(result)})
}

// recordTowerExpOfImaginaryArctan records exp(r·i·arctan(u)) = (1+i·u)^r·(1+u²)^(−r/2) for an
// integer r and u real (rewriteExpImaginaryArctan): with √−1 a constant, 2i·arctan(u) is the
// logarithm of (1+i·u)/(1−i·u) (Lemma 9.3.3 case 1c), so b = (r/2)·log((1+i·u)/(1−i·u)) solves (9.9)
// with the rational r/2 and exp(b) is not a monomial; for odd r it is algebraic of degree 2 over K.
func recordTowerExpOfImaginaryArctan(df *DifferentialField, r *big.Rat, u, value ast.Expr, result *RationalFunc) {
	rec := df.recorder()
	if rec == nil || r == nil {
		return
	}
	s := beginTowerStep(rec, "tower.exp.imaginary_arctan", "Is a new exponential a monomial?")
	defer rec.End(s)
	s.Why = "the integrand contains exp(b) with b an integer multiple of i*arctan(u)"
	s.Justify = Justification{
		Theorem: "Lemma 9.3.3 case 1c, p.287, and Corollary 9.3.1(ii), p.284 (algorithm p.285)",
		Guarantees: "2i·arctan(u) is the logarithm of (1+i*u)/(1-i*u), so b = (r/2)·log((1+i*u)/(1-i*u)) solves (9.9) with r/2 " +
			"rational: exp(b) is not a monomial. For real u, cos(arctan u) = 1/sqrt(1+u^2) > 0 and sin(arctan u) = u/sqrt(1+u^2), " +
			"so exp(b) = (1+i*u)^r*(1+u^2)^(-r/2) on the principal branch",
	}
	s.AddInput("b", FieldValue{Tower: fmt.Sprintf("(%s)*i*arctan(%s)", r.RatString(), astToString(u))})
	s.AddWork("rational solution", fmt.Sprintf("r/2 = %s on log((1+i*u)/(1-i*u))", new(big.Rat).Quo(r, big.NewRat(2, 1)).RatString()))
	s.AddWork("exp(b)", astToString(value))
	s.AddOutput("exp(b)", FieldValue{Tower: fmt.Sprint(result)})
}

// recordTowerExpFamilies records the rewrite of dependent exponentials over common generators,
// made before the tower is built (exp_primitive_generator.go, exp_lattice_generators.go).
func recordTowerExpFamilies(df *DifferentialField, rewrites map[string]expGeneratorRewrite, args []ast.Expr) {
	rec := df.recorder()
	if rec == nil || len(rewrites) == 0 {
		return
	}
	s := beginTowerStep(rec, "tower.exp.family", "Dependent exponentials over common generators")
	defer rec.End(s)
	s.Why = "the exponents of these exponentials are Q-linearly dependent modulo constants, so (9.9) has a solution among them and they cannot all be monomials"
	s.Justify = Justification{
		Theorem: "Corollary 9.3.1(ii), p.284 (algorithm p.285), and Theorem 5.1.2, pp.130-131",
		Guarantees: "each exp(A_i) becomes exp(d_i)·Π exp(η_j)^(n_ij) with d_i constant and n_ij integers, over generators exp(η_j) " +
			"whose η_j' are Q-linearly independent, so each generator is a monomial; when the dependency spans several exponents the " +
			"η_j are a Z-basis of the lattice of exponents",
	}
	keys := make([]string, 0, len(rewrites))
	byKey := map[string]ast.Expr{}
	for _, a := range args {
		byKey[formatExprKey(a)] = a
	}
	for k := range rewrites {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	for _, k := range keys {
		arg, ok := byKey[k]
		if !ok {
			continue
		}
		from := astToString(ast.NewCall("exp", arg))
		to := astToString(substituteExpOverGenerators(ast.NewCall("exp", arg), rewrites))
		if from == to {
			continue // the generator itself
		}
		s.AddWork(from, to)
	}
}

// recordTowerTanMonomial records t = tan(b) adjoined as a monomial: (9.15) has no rational solution.
func recordTowerTanMonomial(df *DifferentialField, varName string, operand *RationalFunc) {
	rec := df.recorder()
	if rec == nil || operand == nil {
		return
	}
	s := beginTowerStep(rec, "tower.tan."+varName, "Is a new tangent a monomial?")
	defer rec.End(s)
	s.Why = "the integrand contains tan(b), and every generator must be a monomial with no new constants (§5.2, p.134)"
	s.Justify = Justification{
		Theorem: "Corollary 9.3.2(iv), p.290 (proof pp.290-291), and Theorem 5.10.1, pp.164-165",
		Guarantees: "sqrt(-1)·Db is the logarithmic derivative of a K(sqrt(-1))-radical iff (9.15) has a solution r_i in Q; " +
			"when it has none, t = tan(b) is a monomial over K and Const(K(t)) = Const(K)",
	}
	s.AddInput("b", FieldValue{Tower: operand.String()})
	terms := collectTanAngleTerms(df)
	if len(terms) == 0 {
		s.AddWork("(9.15) unknowns", "none: no tangent, arc-tangent or primitive angle yet")
	} else {
		parts := make([]string, 0, len(terms))
		for _, t := range terms {
			parts = append(parts, fmt.Sprintf("D(%s) = %s", t.angle, t.deriv))
		}
		s.AddWork("(9.15) unknowns", strings.Join(parts, "; "))
	}
	s.AddWork("(9.15): Σ r_i·(those derivatives) = Db, with Db", df.DerivOp.DerivRationalFunc(operand).Simplify().String())
	s.AddWork("rational solutions", "none")
	s.AddOutput(varName, FieldValue{Tower: "tan(" + operand.String() + "), a monomial"})
}

// recordTowerTanRewrite records tan(b) rewritten through existing angles: (9.15) has the solution
// in dep.
func recordTowerTanRewrite(df *DifferentialField, operand *RationalFunc, dep *tanStructureDependency, subst *RationalFunc) {
	rec := df.recorder()
	if rec == nil || operand == nil || dep == nil {
		return
	}
	s := beginTowerStep(rec, "tower.tan.rewrite", "Is a new tangent a monomial?")
	defer rec.End(s)
	s.Why = "the integrand contains tan(b), and every generator must be a monomial with no new constants (§5.2, p.134)"
	s.Justify = Justification{
		Theorem:    "Corollary 9.3.2(iv), p.290, and Theorem 9.3.2, p.288",
		Guarantees: "a solution of (9.15) writes b = Σ r_i θ_i + c with c constant, so tan(b) is a rational function of the tan θ_i and tan(c)",
	}
	s.AddInput("b", FieldValue{Tower: operand.String()})
	parts := make([]string, 0, len(dep.terms))
	for i, t := range dep.terms {
		parts = append(parts, fmt.Sprintf("r(%s) = %s", t.angle, dep.coeffs[i].RatString()))
	}
	s.AddWork("rational solution", strings.Join(parts, ", "))
	s.AddWork("c = b - Σ r_i θ_i", fmt.Sprint(dep.offset))
	s.AddOutput("tan(b)", FieldValue{Tower: fmt.Sprint(subst)})
}
