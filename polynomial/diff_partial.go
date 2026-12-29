package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"slices"
	"sort"
	"strings"

	"ferratica/ast"
	"ferratica/internal/f64eval"
)

// Partial derivatives for the commands diff, gradient, hessian, jacobian and critical
// (cmd/vector_calculus_cli.go), on the arithmetic of diff_collect.go.

// diffProgramFunctions are the names, in lower case, of the functions of this program that have a
// meaning of their own beside those f64eval evaluates: a call of one is not a call of an undefined
// function, so diff declines it when the engine has no rule for its derivative. The spellings are
// those of derivativeOfCall, canonicalSpecialOutputFunctionName and the evaluators.
var diffProgramFunctions = func() map[string]bool {
	names := map[string]bool{}
	for _, n := range strings.Fields(`
		abs modulus sgn sign re im arg conj conjugate real imag floor ceil ceiling round frac trunc
		min max mod gcd lcm heaviside unitstep step delta diracdelta dirac piecewise if
		sqrt cbrt root exp log ln log2 log10
		sin cos tan cot sec csc sinc sinh cosh tanh coth sech csch
		asin acos atan acot asec acsc asinh acosh atanh acoth asech acsch atan2 arctan2
		arcsin arccos arctan arccot arcsec arccsc arcsinh arccosh arctanh arccoth arcsech arccsch
		arsinh arcosh artanh arcoth arsech arcsch
		erf erfc erfi inverf inverseerf inverfc inverseerfc ierfc inerfc repeatederfc
		repeatederfcintegral dawson dawsonf fresnels fresnel_s fresnelc fresnel_c
		gamma lngamma loggamma lowergamma gammalower gammainc gamma_inc incompletegamma uppergamma
		gammaupper gammap gammaq regularizedgammap regularizedgammaq gammaregularizedp
		gammaregularizedq factorial binomial choose pochhammer beta incompletebeta beta_inc betainc
		betaincomplete regularizedincompletebeta ibeta betaregularized digamma psi polygamma trigamma
		zeta riemannzeta zetaprime hurwitzzeta zeta_hurwitz dirichletl lerchphi eta
		ei e1 ein expintegrale exponentialintegrale expintegrale1 si sineintegral ci cosineintegral
		cin shi chi li li2 li_2 dilog dilogarithm cl2 cl_2 clausen clausen2 polylog
		ellipticf elliptic_f elliptice elliptic_e ellipticpi elliptic_pi elliptick elliptic_k
		sn cn dn jacobisn jacobicn jacobidn jacobiam jacobi_sn jacobi_cn jacobi_dn
		wp weierstrassp weierstrasspprime weierstrasszeta weierstrasssigma
		airy airyai airybi airy_ai airy_bi airyaiprime airybiprime
		besselj bessely besseli besselk hankelh1 hankelh2 struveh struvel lommels1 lommels2 lommel
		angerj webere kelvinber kelvinbei
		legendre legendrep legendreq laguerre laguerrel hermite hermiteh chebyshevt chebyshevu
		gegenbauer gegenbauerc jacobip
		hypergeometric hypergeometric0f1 hypergeometric1f1 hypergeometric2f1 hypergeometricpfq
		hypergeometricu hyp1f1 hyp2f1 kummerm kummeru whittakerm whittakerw appellf1 meijerg
		parabolic_cylinder_d parabolic_cylinder_u parabolic_cylinder_v pcfd pcfu pcfv paraboliccylinderd
		lambertw productlog bernoulli bernoulli_poly euler_phi totient sigma tau mobius
		sum product int integrate integral limit diff derivative rootof rootsum residue list matrix
		subst unintegrable cannotintegrate hold`) {
		names[n] = true
	}
	for _, n := range f64eval.Functions() {
		names[n] = true
	}
	for _, f := range ast.FunctionTable() {
		known := derivativeRules[f.Key] != nil
		for _, functions := range digitsFunctions {
			known = known || functions[f.Key] != nil
		}
		for _, n := range f.Spellings {
			names[n] = names[n] || known
		}
	}
	return names
}()

// diffUndefinedFunction reports a name that no function of this program has, so that f(x) is a
// function without a definition.
func diffUndefinedFunction(name string) bool {
	return !strings.HasPrefix(name, ast.RootOfHead+":") && !diffProgramFunctions[strings.ToLower(name)] && !diffConstantName(name) &&
		!isReservedREPLCommandCall(strings.ToLower(name))
}

func diffConstantName(name string) bool {
	switch name {
	case "e", "i", "I", "E", "pi", "Pi", "π":
		return true
	}
	return false
}

// diffCheckNames declines an expression in which a call of an undefined function may be a product:
// the parser reads x(x+1) as the function x at x+1.
func diffCheckNames(exprs []ast.Expr, variables []string) error {
	symbols, functions := map[string]bool{}, map[string]bool{}
	var order []string
	var walk func(e ast.Expr)
	called := func(name string) {
		if !functions[name] {
			functions[name] = true
			order = append(order, name)
		}
	}
	walk = func(e ast.Expr) {
		switch n := e.(type) {
		case *ast.Symbol:
			symbols[n.Name] = true
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.BinaryExpr:
			walk(n.Left)
			walk(n.Right)
		case *ast.CallExpr:
			args := n.Args
			if ast.IsDerivativeCall(n) {
				_, f, at := ast.DerivativeParts(n)
				if s, ok := f.(*ast.Symbol); ok {
					called(s.Name)
				}
				args = at
			} else if !ast.IsListCall(n) {
				called(n.Callee.Name)
			}
			for _, a := range args {
				walk(a)
			}
		}
	}
	for _, e := range exprs {
		walk(e)
	}
	for _, v := range variables {
		symbols[v] = true
	}
	for _, name := range order {
		if diffConstantName(name) {
			return fmt.Errorf("%s(...) reads as a function named %s, which is a constant: write %s*(...) for a product", name, name, name)
		}
		if symbols[name] && diffUndefinedFunction(name) {
			return fmt.Errorf("%s is both a symbol and a function: write %s*(...) for a product, or give the function another name", name, name)
		}
	}
	return nil
}

// newDiffCollector is a collector for expressions in these variables.
func newDiffCollector(exprs []ast.Expr, variables []string) (*dcCollector, error) {
	if err := diffCheckNames(exprs, variables); err != nil {
		return nil, err
	}
	taken := map[string]bool{}
	for _, v := range variables {
		taken[v] = true
	}
	for _, e := range exprs {
		mapExprAST(e, func(n ast.Expr) ast.Expr {
			if s, ok := n.(*ast.Symbol); ok {
				taken[s.Name] = true
			}
			return n
		})
	}
	c := newDCCollector()
	c.probe = "dcProbe"
	for taken[c.probe] {
		c.probe += "_"
	}
	return c, nil
}

// diffNeedsCollector reports an expression that DiffExprString has never answered: one that calls a
// function without a definition.
func diffNeedsCollector(e ast.Expr) bool {
	found := false
	mapExprAST(e, func(n ast.Expr) ast.Expr {
		if call, ok := n.(*ast.CallExpr); ok && !ast.IsListCall(call) {
			if ast.IsDerivativeCall(call) || call.Callee != nil && diffUndefinedFunction(call.Callee.Name) {
				found = true
			}
		}
		return n
	})
	return found
}

// DiffResult is the derivative of an expression, or of every entry of a list or a matrix.
type DiffResult struct {
	Text string
	// Matrix holds the entries when the input is a matrix: a list of lists of equal length.
	Matrix [][]string
	// Excluded names the points where the function is defined and Text says nothing about its
	// derivative, as equations ("x = 3"): those where two cases of a function by cases meet and the
	// function is not differentiable, or was not shown to be. See piecewise_diff.go.
	Excluded []string
}

// DiffPartialString differentiates expr with respect to each of variables in turn. A list is
// differentiated entry by entry. The first derivative of an expression without undefined functions
// is that of DiffExprString in display form; every other one has its like terms collected
// (diff_collect.go). Partial derivatives commute, so the variables are taken in alphabetical order:
// then the text does not depend on the order in which they are given, down to the order of the terms.
func DiffPartialString(expr string, variables []string) (DiffResult, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return DiffResult{}, err
	}
	if len(variables) == 0 {
		return DiffResult{}, fmt.Errorf("no variable to differentiate in")
	}
	if len(variables) > dcMaxOrder {
		return DiffResult{}, fmt.Errorf("derivatives are taken up to order %d in all", dcMaxOrder)
	}
	variables = append([]string(nil), variables...)
	sort.Strings(variables)
	list, isList := parsed.(*ast.CallExpr)
	if !isList || !ast.IsListCall(list) {
		text, excluded, err := diffEntry(parsed, variables)
		return DiffResult{Text: text, Excluded: excluded}, err
	}
	var excluded []string
	text, err := diffListText(list, variables, &excluded)
	if err != nil {
		return DiffResult{}, err
	}
	out := DiffResult{Text: text, Excluded: excluded}
	if rows, ok := diffMatrixRows(list); ok {
		out.Matrix = make([][]string, len(rows))
		for i, row := range rows {
			for _, entry := range row {
				t, _, err := diffEntry(entry, variables)
				if err != nil {
					return DiffResult{}, err
				}
				out.Matrix[i] = append(out.Matrix[i], t)
			}
		}
	}
	return out, nil
}

// diffListText also collects the excluded points of the entries, each once.
func diffListText(list *ast.CallExpr, variables []string, excluded *[]string) (string, error) {
	entries := make([]string, len(list.Args))
	for i, a := range list.Args {
		var err error
		if inner, ok := a.(*ast.CallExpr); ok && ast.IsListCall(inner) {
			entries[i], err = diffListText(inner, variables, excluded)
		} else {
			var points []string
			entries[i], points, err = diffEntry(a, variables)
			for _, p := range points {
				if !slices.Contains(*excluded, p) {
					*excluded = append(*excluded, p)
				}
			}
		}
		if err != nil {
			return "", err
		}
	}
	return "[" + strings.Join(entries, ", ") + "]", nil
}

// diffMatrixRows are the rows of a list of nonempty lists of equal length that hold no list.
func diffMatrixRows(list *ast.CallExpr) ([][]ast.Expr, bool) {
	rows := make([][]ast.Expr, len(list.Args))
	for i, a := range list.Args {
		row, ok := a.(*ast.CallExpr)
		if !ok || !ast.IsListCall(row) || len(row.Args) == 0 {
			return nil, false
		}
		for _, entry := range row.Args {
			if c, ok := entry.(*ast.CallExpr); ok && ast.IsListCall(c) {
				return nil, false
			}
		}
		rows[i] = row.Args
		if len(row.Args) != len(rows[0]) {
			return nil, false
		}
	}
	return rows, len(rows) > 0
}

// diffHoldsList reports a list inside e, other than those the parser makes of the orders and the
// arguments of Derivative(1, 0)(f)(x, y).
func diffHoldsList(e ast.Expr) bool {
	found := false
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		switch n := n.(type) {
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.BinaryExpr:
			walk(n.Left)
			walk(n.Right)
		case *ast.CallExpr:
			if ast.IsListCall(n) {
				found = true
				return
			}
			args := n.Args
			if ast.IsDerivativeCall(n) {
				_, _, args = ast.DerivativeParts(n)
			}
			for _, a := range args {
				walk(a)
			}
		}
	}
	walk(e)
	return found
}

// diffEntry is the derivative of one expression, and the points it leaves out (DiffResult.Excluded).
// max and min have no rule of their own: they are differentiated by cases once the rules have
// declined them.
func diffEntry(e ast.Expr, variables []string) (text string, excluded []string, err error) {
	if diffHoldsSteps(e, variables) {
		return diffWithSteps(e, variables)
	}
	if holdsCases(e) {
		return diffByCases(e, variables)
	}
	text, err = diffEntryByRules(e, variables)
	if err != nil {
		if cases, ok := stepsAsCases(e, "max", "min"); ok {
			if byCases, points, casesErr := diffByCases(cases, variables); casesErr == nil {
				return byCases, points, nil
			}
		}
	}
	return text, nil, err
}

func diffEntryByRules(e ast.Expr, variables []string) (string, error) {
	if len(variables) == 1 && !diffNeedsCollector(e) && !diffHoldsList(e) {
		text, err := diffExprText(e, variables[0])
		switch {
		case err == nil:
			return TidyDisplayString(text), nil
		case !errors.Is(err, errPathFunctionCall):
			return "", err
		}
		// A function of several arguments with no rule: the collector names it.
	}
	c, err := newDiffCollector([]ast.Expr{e}, variables)
	if err != nil {
		return "", err
	}
	return c.derivativeText(e, variables)
}

func (c *dcCollector) derivativeText(e ast.Expr, variables []string) (text string, err error) {
	defer dcGuard(&err)
	s := c.read(diffRadicalForm(e))
	for _, v := range variables {
		s = c.diff(s, v)
	}
	return c.text(s), nil
}

// vectorField reads the entries once, and holds what differentiates them.
type vectorField struct {
	c       *dcCollector
	entries []*dcSum
	vars    []string
	source  ast.Expr // the function of scalarField as given
}

func newVectorField(exprs []ast.Expr, vars []string) (f *vectorField, err error) {
	c, err := newDiffCollector(exprs, vars)
	if err != nil {
		return nil, err
	}
	defer dcGuard(&err)
	f = &vectorField{c: c, vars: vars}
	for _, e := range exprs {
		f.entries = append(f.entries, c.read(diffRadicalForm(e)))
	}
	return f, nil
}

func (f *vectorField) gradient(entry *dcSum) []*dcSum {
	out := make([]*dcSum, len(f.vars))
	for i, v := range f.vars {
		out[i] = f.c.diff(entry, v)
	}
	return out
}

// hessian computes the entries on and above the diagonal; the others are the same functions.
func (f *vectorField) hessian(gradient []*dcSum) [][]*dcSum {
	out := make([][]*dcSum, len(f.vars))
	for i := range out {
		out[i] = make([]*dcSum, len(f.vars))
	}
	for i := range f.vars {
		for j := i; j < len(f.vars); j++ {
			d := f.c.diff(gradient[i], f.vars[j])
			out[i][j], out[j][i] = d, d
		}
	}
	return out
}

func (f *vectorField) texts(row []*dcSum) []string {
	out := make([]string, len(row))
	for i, s := range row {
		out[i] = f.c.text(s)
	}
	return out
}

func scalarField(expr string, vars []string) (*vectorField, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return nil, err
	}
	if diffHoldsList(parsed) {
		return nil, fmt.Errorf("the expression is a list, not one function: jacobian takes a list")
	}
	f, err := newVectorField([]ast.Expr{parsed}, vars)
	if err != nil {
		return nil, err
	}
	f.source = parsed
	return f, nil
}

// GradientStrings are the first derivatives of expr in each of vars.
func GradientStrings(expr string, vars []string) (out []string, err error) {
	f, err := scalarField(expr, vars)
	if err != nil {
		return nil, err
	}
	defer dcGuard(&err)
	return f.texts(f.gradient(f.entries[0])), nil
}

// HessianStrings is the matrix of the second derivatives of expr.
func HessianStrings(expr string, vars []string) (out [][]string, err error) {
	f, err := scalarField(expr, vars)
	if err != nil {
		return nil, err
	}
	defer dcGuard(&err)
	h := f.hessian(f.gradient(f.entries[0]))
	out = make([][]string, len(h))
	for i := range h {
		out[i] = make([]string, len(h))
		for j := range h {
			if j < i {
				out[i][j] = out[j][i]
			} else {
				out[i][j] = f.c.text(h[i][j])
			}
		}
	}
	return out, nil
}

// JacobianStrings has a row for each entry of the list and a column for each variable. An
// expression that is not a list is one row.
func JacobianStrings(list string, vars []string) (out [][]string, err error) {
	parsed, err := parseStandaloneExpr(list)
	if err != nil {
		return nil, err
	}
	entries := []ast.Expr{parsed}
	if call, ok := parsed.(*ast.CallExpr); ok && ast.IsListCall(call) {
		entries = call.Args
	}
	if len(entries) == 0 {
		return nil, fmt.Errorf("the list of functions is empty")
	}
	for _, e := range entries {
		if diffHoldsList(e) {
			return nil, fmt.Errorf("the entries of the list must be functions, not lists")
		}
	}
	f, err := newVectorField(entries, vars)
	if err != nil {
		return nil, err
	}
	defer dcGuard(&err)
	for _, entry := range f.entries {
		out = append(out, f.texts(f.gradient(entry)))
	}
	return out, nil
}

// DirectionalResult is the derivative of a function along a vector.
type DirectionalResult struct {
	Gradient   []string
	Derivative string
	// Conditions hold for the vector to have a direction: "a^2 + b^2 != 0".
	Conditions []string
}

// DirectionalDerivativeStrings is the gradient of expr times direction/|direction|. The entries of
// the direction, a list, are real; symbols in it are taken to be.
func DirectionalDerivativeStrings(expr, direction string, vars []string) (out DirectionalResult, err error) {
	v, err := parseStandaloneExpr(direction)
	if err != nil {
		return out, &ExactInputError{Msg: fmt.Sprintf("cannot read the direction: %v", err)}
	}
	list, ok := v.(*ast.CallExpr)
	if !ok || !ast.IsListCall(list) || len(list.Args) != len(vars) {
		return out, &ExactInputError{Msg: fmt.Sprintf("the direction is a list with one entry for each of the %d variables, such as [3, 4]", len(vars))}
	}
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return out, err
	}
	if diffHoldsList(parsed) {
		return out, fmt.Errorf("the expression is a list, not one function")
	}
	f, err := newVectorField(append([]ast.Expr{parsed}, list.Args...), vars)
	if err != nil {
		return out, err
	}
	defer dcGuard(&err)
	c := f.c
	gradient := f.gradient(f.entries[0])
	square, product := &dcSum{}, &dcSum{}
	for i, entry := range f.entries[1:] {
		if entry.hasUnit() {
			return out, fmt.Errorf("the direction must be real")
		}
		square.addScaled(c.mul(entry, entry), dcOneRat)
		product.addScaled(c.mul(gradient[i], entry), dcOneRat)
	}
	if len(square.symbols()) == 0 {
		zero, err := solveDecideZero(ast.Format(square.expr()))
		if err != nil {
			return out, err
		}
		if zero {
			return out, &ExactInputError{Msg: "the direction is the zero vector"}
		}
	} else {
		out.Conditions = []string{c.text(square) + " != 0"}
	}
	out.Gradient = f.texts(gradient)
	out.Derivative = c.text(c.mul(product, c.power(square, dcConst(big.NewRat(-1, 2)))))
	return out, nil
}

// symbols are the symbols of s other than pi and e.
func (s *dcSum) symbols() []string {
	deps := map[string]bool{}
	s.addDeps(deps)
	var out []string
	for d := range deps {
		if !diffConstantName(d) {
			out = append(out, d)
		}
	}
	sort.Strings(out)
	return out
}
