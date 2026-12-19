package polynomial

import (
	"errors"
	"fmt"
	"math"
	"math/cmplx"
	"sort"
	"strconv"
	"strings"
	"time"

	"ferratica/parser"
)

// Steps mode: int(f, x, steps) (docs/teaching_trace_report.md §4.1, §4.4; Ferratica-2tlmv).
//
// Two runs. The SHIP run is the public API, unchanged: its answer is what the user is given. The
// DERIVATION run is the exact core (integrateExprExactCore) with a step recorder; it decides
// nothing about the shipped answer and never changes it. The report then translates the core's
// answer out of the tower and reconciles the two runs (§4.1 step 3).

// stepsDerivationTimeLimit bounds the derivation run. A stop at the limit is "undecided", never a
// verdict, and it cannot affect the shipped answer, which the ship run has already produced.
const stepsDerivationTimeLimit = 60 * time.Second

// StepsTowerLine is one generator of the derivation run's tower.
type StepsTowerLine struct {
	Var        string // the tower variable, e.g. t1
	Kind       string // e.g. "hyperexponential monomial"
	Expression string // the real expression, e.g. exp(x)
	Derivative string // D(t1), in tower variables
}

// StepsConstant is a constant the builder adjoined, with what it denotes.
type StepsConstant struct {
	Var     string
	Denotes string
	Note    string // e.g. the branch-constant explanation of a dependent logarithm
}

// StepsReport is the answer to one steps request.
type StepsReport struct {
	Expr, Variable string

	Ship     *IntegrationOutcome
	ShipText string // what the public API prints (text syntax)

	Derivation    *Derivation
	DerivationErr string // the derivation run failed to start or was stopped (undecided)
	Tower         []StepsTowerLine
	TowerSteps    []*DerivationStep // the builder's structure-theorem decisions (steps_tower.go)
	Constants     []StepsConstant
	CoreAnswer    FieldValue // the derivation run's antiderivative: tower form and translated form
	CoreVerified  string     // the verifier's own description of its check, when it certified
	CoreCheck     string     // the verifier's description when it did NOT certify the core's answer
	Reconcile     []string
}

// IntegrateSteps runs both runs for expr.
func IntegrateSteps(expr, variable string, mode AlgebraicLogDisplayMode) (*StepsReport, error) {
	ship, err := integrateStringOutcome(expr, variable, nil, mode)
	if err != nil {
		return nil, err
	}
	shipText, err := RenderIntegrationOutputWithContext(expr, variable, publicIntegrationText(ship), OutputSyntaxText)
	if err != nil {
		shipText = publicIntegrationText(ship)
	}
	rep := &StepsReport{Expr: expr, Variable: variable, Ship: ship, ShipText: shipText}

	opts := &IntegrateOptions{
		AllowSplit: true, AllowHeuristics: true, Verify: true, DisplayMode: mode,
		TimeLimit: stepsDerivationTimeLimit, steps: newStepRecorder(), Faithful: true,
	}
	opts.resolveIntegrationDeadline()
	core, cerr := integrateExprExactCore(expr, variable, opts, nil)
	switch {
	case cerr != nil:
		rep.DerivationErr = cerr.Error()
		if errors.Is(cerr, errIntegrationTimeLimit) {
			rep.DerivationErr = fmt.Sprintf("the derivation run reached its %v limit", stepsDerivationTimeLimit)
		}
		rep.Derivation = &Derivation{Verdict: DerivationUndecided, Steps: opts.steps.Steps(),
			StoppedAt: "the exact core stopped: " + rep.DerivationErr + ". This is not a proof."}
		rep.TowerSteps = stepsTowerCertificates(rep.Derivation.Steps, nil)
	case core == nil:
		rep.Derivation = &Derivation{Verdict: DerivationUndecided, StoppedAt: "the exact core returned nothing. This is not a proof."}
	default:
		rep.Derivation = core.Derivation
		rep.Tower, rep.Constants = stepsTower(core)
		if core.Derivation != nil {
			rep.TowerSteps = stepsTowerCertificates(core.Derivation.Steps, core.Field)
		}
		if core.Result != nil && core.Result.IsElementary {
			reduced := reduceRationalPartForSteps(*core.Result, stepsTopVariable(core, variable))
			rep.CoreAnswer = FieldValue{
				Tower:  strings.TrimSpace(FormatIntegrationResult(&reduced, variable)),
				Values: stepsTranslate(core, variable, opts),
			}
		}
		if core.Verification.Certifies() {
			rep.CoreVerified = strings.TrimSpace(core.Verification.Details)
		} else if core.Verification != nil {
			rep.CoreCheck = strings.TrimSpace(core.Verification.Details)
		}
	}
	rep.Reconcile = stepsReconcile(rep)
	return rep, nil
}

// stepsTranslate writes the core's answer with the generators substituted. It is
// formatExactCoreForService with the Weierstrass post-process applied FIRST, on a copy:
// applyWeierstrassPostProcess moves the rational part into its trig form and zeroes it in the
// result, so formatting before it printed the rational part twice (and mutated core.Result). The
// other callers (integrate_string.go, integrate_string_support.go) already use this order.
func stepsTranslate(core *integrationExactCore, variable string, opts *IntegrateOptions) string {
	if core == nil || core.Result == nil {
		return ""
	}
	res := reduceRationalPartForSteps(*core.Result, stepsTopVariable(core, variable))
	trigRational, _ := applyWeierstrassPostProcess(&res, variable, core.Builder)
	formatted := FormatIntegrationResultWithMode(&res, variable, opts.DisplayMode)
	if shouldUseASTResultConversion() {
		if astFormatted, ok := formatIntegrationResultViaAST(&res, variable); ok {
			formatted = astFormatted
		}
	}
	return strings.TrimSpace(FinalizeOutput(formatted, OutputFinalizeOptions{
		Variable:                      variable,
		Builder:                       core.Builder,
		VarSubstitutions:              res.VarSubstitutions,
		TrigArg:                       res.TrigArg,
		TrigRational:                  trigRational,
		ApplyLegacyTrigSimplification: true,
	}))
}

// stepsTopVariable is the main variable of the core's rational part: the top generator of the
// derivation run's field, or the integration variable when the field has no extension.
func stepsTopVariable(core *integrationExactCore, variable string) string {
	if core != nil && core.Field != nil {
		if v := core.Field.GetTopVariable(); v != "" {
			return v
		}
	}
	return variable
}

// reduceRationalPartForSteps returns a copy of res whose rational part num/den is in lowest terms.
// The integrator carries the rational part as the pair it computed, e.g. (x^2 - x)*t1 over x for
// the integral of x*exp(x); the derivation shows the reduced form, (x - 1)*t1. The pair is read as
// one rational function of the tower variables and the integration variable, simplified, and
// written back with topVar as the main variable. On any failure the original is kept: this only
// changes how the same rational function is written, never its value.
func reduceRationalPartForSteps(res IntegrationResult, topVar string) IntegrationResult {
	if res.RationalPartNum == nil || res.RationalPartDen == nil || res.RationalPartNum.IsZero() {
		return res
	}
	rf, err := polyOverFieldFracToRationalFuncMultivariate(res.RationalPartNum, res.RationalPartDen)
	if err != nil || rf == nil {
		return res
	}
	rf = rf.Simplify()
	if rf == nil || rf.Num == nil || rf.Den == nil {
		return res
	}
	num := RationalFuncToPolyOverField(NewRationalFunc(rf.Num, polyOne), topVar)
	den := RationalFuncToPolyOverField(NewRationalFunc(rf.Den, polyOne), topVar)
	if num == nil || den == nil || den.IsZero() {
		return res
	}
	res.RationalPartNum, res.RationalPartDen = num, den
	return res
}

// stepsTower lists the generators of the derivation run's field, with their real expressions
// (the builder's VarToExpr), and the constants the builder adjoined.
func stepsTower(core *integrationExactCore) ([]StepsTowerLine, []StepsConstant) {
	if core == nil || core.Field == nil {
		return nil, nil
	}
	var vte map[string]ExtensionInfo
	if core.Builder != nil {
		vte = core.Builder.VarToExpr
	}
	exprOf := func(v string) string {
		if info, ok := vte[v]; ok && info.FuncName != "" {
			if info.FuncName == "const" {
				return info.ArgStr
			}
			return info.FuncName + "(" + info.ArgStr + ")"
		}
		return ""
	}
	var tower []StepsTowerLine
	inTower := map[string]bool{}
	for _, ext := range core.Field.Extensions {
		if ext == nil {
			continue
		}
		inTower[ext.Var] = true
		line := StepsTowerLine{Var: ext.Var, Kind: stepsExtensionKind(ext.Type), Expression: exprOf(ext.Var)}
		if ext.Deriv != nil {
			line.Derivative = ext.Deriv.String()
		}
		tower = append(tower, line)
	}
	var consts []StepsConstant
	names := make([]string, 0, len(vte))
	for v := range vte {
		names = append(names, v)
	}
	sort.Strings(names)
	for _, v := range names {
		info := vte[v]
		if inTower[v] || core.Field.DerivOp == nil || !core.Field.DerivOp.ConstantVars[v] {
			continue
		}
		c := StepsConstant{Var: v, Denotes: exprOf(v)}
		if info.FuncName == "const" && strings.HasPrefix(v, "clogd") {
			// dependentLogWithConstant (builder.go): c = t - v, Bronstein p.285.
			c.Note = "a dependent logarithm's constant c = log(u) - v with D(c) = 0 (Bronstein p.285). " +
				"On principal branches it is locally constant: 0 or a multiple of 2*pi*i on the regions " +
				"cut out by the branch cuts (unwinding number, Corless-Jeffrey eq. (5), p.28; Theorems pp.30-31)"
		}
		consts = append(consts, c)
	}
	return tower, consts
}

// stepsTowerCertificates returns the tower decisions among the recorded top-level steps. A
// certificate for a generator that is not in the final field (an abandoned build attempt) is left
// out; with a nil field every decision is kept.
func stepsTowerCertificates(steps []*DerivationStep, field *DifferentialField) []*DerivationStep {
	var out []*DerivationStep
	for _, s := range steps {
		if s == nil || !strings.HasPrefix(s.ID, "tower.") {
			continue
		}
		parts := strings.SplitN(s.ID, ".", 3)
		if field != nil && len(parts) == 3 {
			switch parts[2] {
			case "dependent", "rewrite", "family", "log": // decisions without a generator of their own
			default:
				if !field.Contains(parts[2]) {
					continue
				}
			}
		}
		out = append(out, s)
	}
	return out
}

func stepsExtensionKind(t ExtensionType) string {
	switch t {
	case ExtensionExp:
		return "hyperexponential monomial"
	case ExtensionLog, ExtensionPrimitive:
		return "primitive monomial"
	case ExtensionTan:
		return "hypertangent monomial"
	case ExtensionArctan:
		return "primitive monomial (arctangent)"
	case ExtensionAlgebraic:
		return "algebraic generator"
	}
	return "generator"
}

// stepsShipProvesNonElementary reports a shipped outcome that prints "Non-elementary integral" as a
// proof: no antiderivative, and semantics proved_non_elementary or certified_abelian_integral.
func stepsShipProvesNonElementary(ship *IntegrationOutcome) bool {
	if ship == nil || ship.Status == IntegrationStatusSuccess {
		return false
	}
	switch classifyIntegrationOutcomeSemantics(ship) {
	case IntegrationSemanticProvedNonElementary, IntegrationSemanticCertifiedAbelianIntegral:
		return strings.TrimSpace(publicIntegrationText(ship)) == nonElementaryIntegralSentinel
	}
	return false
}

// stepsReconcile compares the two runs (spec §4.1 step 3 and decision 3 of §8).
func stepsReconcile(rep *StepsReport) []string {
	var out []string
	ship := rep.Ship
	d := rep.Derivation
	shipElementaryAnswer := ship != nil && ship.Status == IntegrationStatusSuccess &&
		!containsNamedSpecialFunction(rep.ShipText)
	route := ""
	if ship != nil && ship.Certificate != nil {
		route = strings.TrimSpace(ship.Certificate.Method)
		if e := strings.TrimSpace(ship.Certificate.Engine); e != "" && e != "exact-core" {
			route = strings.TrimSpace(e + " / " + route)
		}
	}
	shipFromCore := ship != nil && ship.Certificate != nil && ship.Certificate.Engine == "exact-core"
	switch {
	case d != nil && d.Verdict == DerivationProvedNotElementary && shipElementaryAnswer:
		out = append(out, "INCONSISTENCY, please report it: the derivation run claims the integral is not elementary, "+
			"but the shipped answer is a verified elementary antiderivative. One of the two is wrong; the claim of "+
			"non-elementarity is withheld.")
	case d != nil && d.Verdict == DerivationElementary && rep.CoreAnswer.Values != "" && ship != nil && ship.Status == IntegrationStatusSuccess:
		same := stepsSameText(rep.CoreAnswer.Values, rep.ShipText)
		switch {
		case same && (shipFromCore || route == ""):
			out = append(out, "The printed answer is the derivation's answer.")
		case same:
			out = append(out, "The printed answer equals the derivation's answer.")
		default:
			out = append(out, "Both answers are verified antiderivatives, so they differ by a locally constant function "+
				"(a constant on each interval, or a branch constant).")
			if c := stepsNumericConstant(rep.ShipText, rep.CoreAnswer.Values, rep.Variable); c != "" {
				out = append(out, c)
			}
		}
		if !shipFromCore && route != "" {
			out = append(out, stepsJoin(fmt.Sprintf("The printed answer was produced by the route %s, which ran before the algorithm above.",
				route), stepsRouteTheorem(ship)))
		}
	case d != nil && d.Verdict == DerivationProvedNotElementary && ship != nil && ship.Status == IntegrationStatusSuccess:
		out = append(out, stepsJoin(fmt.Sprintf("The derivation proves that no elementary antiderivative exists. The printed "+
			"answer, in terms of a special function, came from %s; it is not a Bronstein/Trager derivation.",
			stepsOr(route, "another route")), stepsRouteTheorem(ship)))
	case d != nil && d.Verdict != DerivationElementary && ship != nil && ship.Status == IntegrationStatusSuccess:
		lead := "The derivation did not decide this integral."
		if rep.CoreAnswer.Tower != "" {
			lead = "The derivation found the candidate under ASSEMBLE but could not verify it in the field, so it does not " +
				"decide this integral."
		}
		out = append(out, stepsJoin(lead, fmt.Sprintf("The printed answer came from %s; it is not a Bronstein/Trager derivation.",
			stepsOr(route, "another route")), stepsRouteTheorem(ship)))
	case d != nil && d.Verdict != DerivationElementary && d.Verdict != DerivationProvedNotElementary && stepsShipProvesNonElementary(ship):
		// The printed "Non-elementary integral" is a proof the derivation above did not make (it does
		// not run the algebraic core's certificates): say where the verdict comes from, so that the
		// VERDICT line "Not decided", which is about the derivation alone, is not read against it.
		lead := "The derivation above did not decide this integral, but the printed verdict is a proof: a certificate of " +
			stepsOr(route, "another route") + " shows that no elementary antiderivative exists."
		reason := ""
		if ship.ExactResult != nil {
			reason = strings.TrimSpace(ship.ExactResult.NonElementaryReason)
		}
		if reason == "" && ship.Certificate != nil {
			reason = strings.TrimSpace(ship.Certificate.Reason)
		}
		out = append(out, lead)
		if reason != "" {
			out = append(out, "Certificate: "+reason)
		}
	case d != nil && d.Verdict == DerivationElementary && ship != nil && ship.Status != IntegrationStatusSuccess:
		out = append(out, "The derivation verified an antiderivative, but the public run printed none (it can stop at a "+
			"budget the derivation run did not reach). Please report it.")
	}
	if len(rep.Constants) > 0 {
		for _, c := range rep.Constants {
			if c.Note != "" {
				out = append(out, fmt.Sprintf("%s = %s is %s.", c.Var, c.Denotes, c.Note))
			}
		}
	}
	return out
}

func stepsRouteTheorem(ship *IntegrationOutcome) string {
	if ship == nil || ship.Certificate == nil {
		return ""
	}
	if r := strings.TrimSpace(ship.Certificate.Reason); r != "" {
		return "Its stated justification: " + r + "."
	}
	return ""
}

// stepsNumericConstant evaluates shipped - derivation at two sample points (principal branches,
// complex arithmetic) and reports the constant when the two values agree (spec §4.1: "compute the
// constant if cheap"). It is a numerical observation at those points, labelled as such; "" when an
// answer cannot be evaluated there or the values differ (the difference may be piecewise).
func stepsNumericConstant(ship, core, variable string) string {
	shipAST, errs := parser.Parse(ship)
	if len(errs) > 0 || shipAST == nil {
		return ""
	}
	coreAST, errs := parser.Parse(core)
	if len(errs) > 0 || coreAST == nil {
		return ""
	}
	points := []complex128{complex(2.5, 0), complex(3.5, 0)}
	var diffs []complex128
	for _, p := range points {
		env := map[string]complex128{variable: p}
		a, errA := cdEval(shipAST, variable, env)
		b, errB := cdEval(coreAST, variable, env)
		if errA != nil || errB != nil {
			return ""
		}
		d := a.v - b.v
		if cmplx.IsNaN(d) || cmplx.IsInf(d) {
			return ""
		}
		diffs = append(diffs, d)
	}
	if cmplx.Abs(diffs[0]-diffs[1]) > 1e-9*math.Max(1, cmplx.Abs(diffs[0])) {
		return ""
	}
	c := diffs[0]
	if cmplx.Abs(c) < 1e-12 {
		return fmt.Sprintf("Numerically the two answers agree at %s = 5/2 and %s = 7/2.", variable, variable)
	}
	val := strconv.FormatFloat(real(c), 'g', 10, 64)
	if math.Abs(imag(c)) > 1e-12 {
		val = fmt.Sprintf("%s %+.10gi", strconv.FormatFloat(real(c), 'g', 10, 64), imag(c))
	}
	return fmt.Sprintf("Numerically, printed - derivation = %s at %s = 5/2 and at %s = 7/2.", val, variable, variable)
}

// stepsJoin joins sentences, dropping empty ones.
func stepsJoin(parts ...string) string {
	var kept []string
	for _, p := range parts {
		if p = strings.TrimSpace(p); p != "" {
			kept = append(kept, p)
		}
	}
	return strings.Join(kept, " ")
}

func stepsOr(s, alt string) string {
	if strings.TrimSpace(s) == "" {
		return alt
	}
	return s
}

// stepsSameText compares two answers after the formatter's own normalization.
func stepsSameText(a, b string) bool {
	return normalizeServiceFormattedForComparison(a) == normalizeServiceFormattedForComparison(b)
}
