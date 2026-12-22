package polynomial

import (
	"ferratica/ast"
	"fmt"
	"strings"
)

type complexSetKind int

const (
	complexSetPlane complexSetKind = iota
	complexSetOpenDisc
	complexSetClosedDisc
	complexSetComplementClosedDisc
	complexSetHalfPlane
	complexSetOpenAnnulus
	complexSetOpenRectangle
	complexSetClosedRectangle
	complexSetOpenSector
	complexSetSlitPlane
	complexSetPlaneMinusPoints
)

type complexSetSpec struct {
	kind complexSetKind

	center *complexConstExpr
	radius ast.Expr

	axis     string
	relation string
	bound    ast.Expr

	inner ast.Expr
	outer ast.Expr

	xMin ast.Expr
	xMax ast.Expr
	yMin ast.Expr
	yMax ast.Expr

	theta1 ast.Expr
	theta2 ast.Expr

	slitKind string

	points []*complexConstExpr
}

func ComplexSetPropertiesString(spec string) (string, error) {
	setSpec, err := parseComplexSetSpec(spec)
	if err != nil {
		return "", err
	}
	return fmt.Sprintf(
		"open=%t, closed=%t, connected=%t, region=%t, bounded=%t, compact=%t",
		setSpec.IsOpen(),
		setSpec.IsClosed(),
		setSpec.IsConnected(),
		setSpec.IsRegion(),
		setSpec.IsBounded(),
		setSpec.IsCompact(),
	), nil
}

func ComplexSetPredicateString(spec, property string) (string, error) {
	setSpec, err := parseComplexSetSpec(spec)
	if err != nil {
		return "", err
	}
	switch strings.ToLower(strings.TrimSpace(property)) {
	case "open":
		return boolString(setSpec.IsOpen()), nil
	case "closed":
		return boolString(setSpec.IsClosed()), nil
	case "bounded":
		return boolString(setSpec.IsBounded()), nil
	case "connected":
		return boolString(setSpec.IsConnected()), nil
	case "region":
		return boolString(setSpec.IsRegion()), nil
	case "compact":
		return boolString(setSpec.IsCompact()), nil
	default:
		return "", fmt.Errorf("unsupported set property %q", property)
	}
}

func ComplexBoundedOnString(expr, setSpecRaw, variable string) (string, error) {
	setSpec, err := parseComplexSetSpec(setSpecRaw)
	if err != nil {
		return "", err
	}
	if !setSpec.IsCompact() {
		return "false (set is not compact)", nil
	}

	variable = normalizeStandaloneVariable(variable, "z")
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	parsed = normalizeComplexFunctionExpr(parsed, variable)
	_, continuity, err := analyzeComplexDomainAndContinuity(parsed, variable)
	if err != nil {
		return "", err
	}
	if ok, reason := setSpec.certifySubsetOfContinuity(continuity); ok {
		return "true (" + reason + ")", nil
	}
	return "false (unable to certify continuity on the compact set)", nil
}

func (s *complexSetSpec) IsOpen() bool {
	if s == nil {
		return false
	}
	switch s.kind {
	case complexSetPlane,
		complexSetOpenDisc,
		complexSetComplementClosedDisc,
		complexSetOpenAnnulus,
		complexSetOpenRectangle,
		complexSetOpenSector,
		complexSetSlitPlane,
		complexSetPlaneMinusPoints:
		return true
	case complexSetHalfPlane:
		return s.relation == ">" || s.relation == "<"
	default:
		return false
	}
}

func (s *complexSetSpec) IsClosed() bool {
	if s == nil {
		return false
	}
	switch s.kind {
	case complexSetPlane,
		complexSetClosedDisc,
		complexSetClosedRectangle:
		return true
	case complexSetHalfPlane:
		return s.relation == ">=" || s.relation == "<="
	default:
		return false
	}
}

func (s *complexSetSpec) IsConnected() bool {
	if s == nil {
		return false
	}
	switch s.kind {
	case complexSetPlane,
		complexSetOpenDisc,
		complexSetClosedDisc,
		complexSetComplementClosedDisc,
		complexSetHalfPlane,
		complexSetOpenAnnulus,
		complexSetOpenRectangle,
		complexSetClosedRectangle,
		complexSetOpenSector,
		complexSetSlitPlane,
		complexSetPlaneMinusPoints:
		return true
	default:
		return false
	}
}

func (s *complexSetSpec) IsBounded() bool {
	if s == nil {
		return false
	}
	switch s.kind {
	case complexSetOpenDisc,
		complexSetClosedDisc,
		complexSetOpenAnnulus,
		complexSetOpenRectangle,
		complexSetClosedRectangle:
		return true
	default:
		return false
	}
}

func (s *complexSetSpec) IsRegion() bool {
	return s != nil && s.IsOpen() && s.IsConnected()
}

func (s *complexSetSpec) IsCompact() bool {
	return s != nil && s.IsClosed() && s.IsBounded()
}

func (s *complexSetSpec) certifySubsetOfContinuity(region complexRegion) (bool, string) {
	if s == nil {
		return false, ""
	}
	if len(region.restrictions) == 0 {
		return true, "continuous on a compact set; bounded by the Extreme Value Theorem"
	}
	for _, restriction := range region.restrictions {
		if !isNamedVariable(restriction.expr, region.variable) {
			return false, ""
		}
		switch restriction.kind {
		case restrictNonZero:
			if !s.certifiesAvoidZero() {
				return false, ""
			}
		case restrictNotInNonPositiveRealAxis:
			if !s.certifiesAvoidNonPositiveRealAxis() {
				return false, ""
			}
		case restrictNotInNegativeRealAxis:
			if !s.certifiesAvoidNegativeRealAxis() {
				return false, ""
			}
		default:
			return false, ""
		}
	}
	return true, "continuous on a compact set; bounded by the Extreme Value Theorem"
}

func (s *complexSetSpec) certifiesAvoidZero() bool {
	if s == nil {
		return false
	}
	switch s.kind {
	case complexSetClosedDisc:
		return discAvoidsOriginStrict(s.center, s.radius)
	case complexSetClosedRectangle:
		return !realIntervalContainsZero(s.xMin, s.xMax) || !realIntervalContainsZero(s.yMin, s.yMax)
	default:
		return false
	}
}

func (s *complexSetSpec) certifiesAvoidNonPositiveRealAxis() bool {
	if s == nil {
		return false
	}
	switch s.kind {
	case complexSetClosedDisc:
		return discAvoidsNonPositiveRealAxis(s.center, s.radius)
	case complexSetClosedRectangle:
		return !realIntervalContainsZero(s.yMin, s.yMax) || realIntervalStrictlyPositive(s.xMin)
	default:
		return false
	}
}

func (s *complexSetSpec) certifiesAvoidNegativeRealAxis() bool {
	if s == nil {
		return false
	}
	switch s.kind {
	case complexSetClosedDisc:
		return discAvoidsNegativeRealAxisConservative(s.center, s.radius)
	case complexSetClosedRectangle:
		return !realIntervalContainsZero(s.yMin, s.yMax) || realIntervalNonNegative(s.xMin)
	default:
		return false
	}
}

func parseComplexSetSpec(spec string) (*complexSetSpec, error) {
	name, args, err := parseComplexSetCall(spec)
	if err != nil {
		return nil, err
	}
	switch name {
	case "plane":
		if len(args) != 0 {
			return nil, fmt.Errorf("usage: plane()")
		}
		return &complexSetSpec{kind: complexSetPlane}, nil
	case "open_disc":
		if len(args) != 2 {
			return nil, fmt.Errorf("usage: open_disc(center, radius)")
		}
		center, err := parseComplexSetConst(args[0])
		if err != nil {
			return nil, err
		}
		radius, err := parsePositiveRealConstExpr(args[1], "radius")
		if err != nil {
			return nil, err
		}
		return &complexSetSpec{kind: complexSetOpenDisc, center: center, radius: radius}, nil
	case "closed_disc":
		if len(args) != 2 {
			return nil, fmt.Errorf("usage: closed_disc(center, radius)")
		}
		center, err := parseComplexSetConst(args[0])
		if err != nil {
			return nil, err
		}
		radius, err := parsePositiveRealConstExpr(args[1], "radius")
		if err != nil {
			return nil, err
		}
		return &complexSetSpec{kind: complexSetClosedDisc, center: center, radius: radius}, nil
	case "complement_closed_disc":
		if len(args) != 2 {
			return nil, fmt.Errorf("usage: complement_closed_disc(center, radius)")
		}
		center, err := parseComplexSetConst(args[0])
		if err != nil {
			return nil, err
		}
		radius, err := parsePositiveRealConstExpr(args[1], "radius")
		if err != nil {
			return nil, err
		}
		return &complexSetSpec{kind: complexSetComplementClosedDisc, center: center, radius: radius}, nil
	case "half_plane":
		if len(args) != 3 {
			return nil, fmt.Errorf("usage: half_plane(re|im, relation, bound)")
		}
		axis := strings.ToLower(strings.TrimSpace(args[0]))
		if axis != "re" && axis != "im" {
			return nil, fmt.Errorf("half_plane axis must be re or im")
		}
		relation := strings.Trim(strings.TrimSpace(args[1]), "\"'")
		switch relation {
		case ">", ">=", "<", "<=":
		default:
			return nil, fmt.Errorf("half_plane relation must be one of >, >=, <, <=")
		}
		bound, err := parseRealConstExpr(args[2], "bound")
		if err != nil {
			return nil, err
		}
		return &complexSetSpec{kind: complexSetHalfPlane, axis: axis, relation: relation, bound: bound}, nil
	case "open_annulus":
		if len(args) != 2 {
			return nil, fmt.Errorf("usage: open_annulus(inner, outer)")
		}
		inner, err := parseNonNegativeRealConstExpr(args[0], "inner radius")
		if err != nil {
			return nil, err
		}
		outer, err := parsePositiveRealConstExpr(args[1], "outer radius")
		if err != nil {
			return nil, err
		}
		if !realConstLessThan(inner, outer) {
			return nil, fmt.Errorf("open_annulus requires inner < outer")
		}
		return &complexSetSpec{kind: complexSetOpenAnnulus, inner: inner, outer: outer}, nil
	case "open_rectangle":
		return parseComplexRectangleSpec(args, false)
	case "closed_rectangle":
		return parseComplexRectangleSpec(args, true)
	case "open_sector":
		if len(args) != 2 {
			return nil, fmt.Errorf("usage: open_sector(theta1, theta2)")
		}
		theta1, err := parseRealConstExpr(args[0], "theta1")
		if err != nil {
			return nil, err
		}
		theta2, err := parseRealConstExpr(args[1], "theta2")
		if err != nil {
			return nil, err
		}
		if !realConstLessThan(theta1, theta2) {
			return nil, fmt.Errorf("open_sector requires theta1 < theta2")
		}
		return &complexSetSpec{kind: complexSetOpenSector, theta1: theta1, theta2: theta2}, nil
	case "slit_plane":
		if len(args) != 1 {
			return nil, fmt.Errorf("usage: slit_plane(nonpositive_real|negative_real)")
		}
		kind := strings.ToLower(strings.Trim(strings.TrimSpace(args[0]), "\"'"))
		if kind != "nonpositive_real" && kind != "negative_real" {
			return nil, fmt.Errorf("slit_plane kind must be nonpositive_real or negative_real")
		}
		return &complexSetSpec{kind: complexSetSlitPlane, slitKind: kind}, nil
	case "plane_minus_points":
		if len(args) == 0 {
			return nil, fmt.Errorf("usage: plane_minus_points(p1[, p2, ...])")
		}
		points := make([]*complexConstExpr, 0, len(args))
		for _, raw := range args {
			point, err := parseComplexSetConst(raw)
			if err != nil {
				return nil, err
			}
			points = append(points, point)
		}
		return &complexSetSpec{kind: complexSetPlaneMinusPoints, points: points}, nil
	default:
		return nil, fmt.Errorf("unsupported complex set constructor %q", name)
	}
}

func parseComplexRectangleSpec(args []string, closed bool) (*complexSetSpec, error) {
	if len(args) != 4 {
		if closed {
			return nil, fmt.Errorf("usage: closed_rectangle(xmin, xmax, ymin, ymax)")
		}
		return nil, fmt.Errorf("usage: open_rectangle(xmin, xmax, ymin, ymax)")
	}
	xMin, err := parseRealConstExpr(args[0], "xmin")
	if err != nil {
		return nil, err
	}
	xMax, err := parseRealConstExpr(args[1], "xmax")
	if err != nil {
		return nil, err
	}
	yMin, err := parseRealConstExpr(args[2], "ymin")
	if err != nil {
		return nil, err
	}
	yMax, err := parseRealConstExpr(args[3], "ymax")
	if err != nil {
		return nil, err
	}
	if !realConstLessThan(xMin, xMax) || !realConstLessThan(yMin, yMax) {
		return nil, fmt.Errorf("rectangle bounds must satisfy min < max")
	}
	kind := complexSetOpenRectangle
	if closed {
		kind = complexSetClosedRectangle
	}
	return &complexSetSpec{
		kind: kind,
		xMin: xMin,
		xMax: xMax,
		yMin: yMin,
		yMax: yMax,
	}, nil
}

func parseComplexSetCall(spec string) (string, []string, error) {
	input := strings.TrimSpace(spec)
	open := strings.Index(input, "(")
	if open <= 0 {
		return "", nil, fmt.Errorf("invalid complex set syntax")
	}
	close := matchingParenIndex(input, open)
	if close != len(input)-1 || close < 0 {
		return "", nil, fmt.Errorf("invalid complex set syntax")
	}
	name := strings.ToLower(strings.TrimSpace(input[:open]))
	inside := strings.TrimSpace(input[open+1 : close])
	if inside == "" {
		return name, []string{}, nil
	}
	args, err := splitComplexSetArgs(inside)
	if err != nil {
		return "", nil, err
	}
	return name, args, nil
}

func splitComplexSetArgs(s string) ([]string, error) {
	var args []string
	start := 0
	depth := 0
	for i, r := range s {
		switch r {
		case '(':
			depth++
		case ')':
			depth--
			if depth < 0 {
				return nil, fmt.Errorf("mismatched parentheses in %q", s)
			}
		case ',':
			if depth == 0 {
				part := strings.TrimSpace(s[start:i])
				if part == "" {
					return nil, fmt.Errorf("empty argument in %q", s)
				}
				args = append(args, part)
				start = i + 1
			}
		}
	}
	if depth != 0 {
		return nil, fmt.Errorf("mismatched parentheses in %q", s)
	}
	last := strings.TrimSpace(s[start:])
	if last == "" {
		return nil, fmt.Errorf("empty argument in %q", s)
	}
	args = append(args, last)
	return args, nil
}

func parseComplexSetConst(raw string) (*complexConstExpr, error) {
	parsed, err := parseStandaloneExpr(raw)
	if err != nil {
		return nil, err
	}
	parsed = normalizeStandaloneExpr(parsed, "z")
	return evalStandaloneComplexConstExpr(parsed)
}

func parseRealConstExpr(raw, label string) (ast.Expr, error) {
	parsed, err := parseStandaloneExpr(raw)
	if err != nil {
		return nil, err
	}
	parsed = normalizeStandaloneExpr(parsed, "z")
	cc, err := evalStandaloneComplexConstExpr(parsed)
	if err != nil {
		return nil, err
	}
	if !isZeroStandaloneRealExpr(cc.Im) {
		return nil, fmt.Errorf("%s must be real", label)
	}
	return cloneExprAST(cc.Re), nil
}

func parseNonNegativeRealConstExpr(raw, label string) (ast.Expr, error) {
	expr, err := parseRealConstExpr(raw, label)
	if err != nil {
		return nil, err
	}
	sign, err := realExprSign(expr)
	if err != nil {
		return nil, err
	}
	if sign < 0 {
		return nil, fmt.Errorf("%s must be non-negative", label)
	}
	return expr, nil
}

func parsePositiveRealConstExpr(raw, label string) (ast.Expr, error) {
	expr, err := parseRealConstExpr(raw, label)
	if err != nil {
		return nil, err
	}
	sign, err := realExprSign(expr)
	if err != nil {
		return nil, err
	}
	if sign <= 0 {
		return nil, fmt.Errorf("%s must be positive", label)
	}
	return expr, nil
}

func realConstLessThan(left, right ast.Expr) bool {
	diff := ast.NewSub(cloneExprAST(right), cloneExprAST(left))
	sign, err := realExprSign(diff)
	return err == nil && sign > 0
}

func realIntervalContainsZero(minExpr, maxExpr ast.Expr) bool {
	minSign, err := realExprSign(minExpr)
	if err != nil {
		return false
	}
	maxSign, err := realExprSign(maxExpr)
	if err != nil {
		return false
	}
	return minSign <= 0 && maxSign >= 0
}

func realIntervalStrictlyPositive(minExpr ast.Expr) bool {
	sign, err := realExprSign(minExpr)
	return err == nil && sign > 0
}

func realIntervalNonNegative(minExpr ast.Expr) bool {
	sign, err := realExprSign(minExpr)
	return err == nil && sign >= 0
}

func discAvoidsOriginStrict(center *complexConstExpr, radius ast.Expr) bool {
	if center == nil || radius == nil {
		return false
	}
	dist := complexModulusExpr(center)
	diff := ast.NewSub(cloneExprAST(dist), cloneExprAST(radius))
	sign, err := realExprSign(diff)
	return err == nil && sign > 0
}

func discAvoidsNonPositiveRealAxis(center *complexConstExpr, radius ast.Expr) bool {
	if center == nil || radius == nil {
		return false
	}
	dist := distanceToNonPositiveRealAxis(center)
	diff := ast.NewSub(cloneExprAST(dist), cloneExprAST(radius))
	sign, err := realExprSign(diff)
	return err == nil && sign > 0
}

func discAvoidsNegativeRealAxisConservative(center *complexConstExpr, radius ast.Expr) bool {
	if center == nil || radius == nil {
		return false
	}
	dist := distanceToNegativeRealAxisConservative(center)
	diff := ast.NewSub(cloneExprAST(dist), cloneExprAST(radius))
	sign, err := realExprSign(diff)
	return err == nil && sign > 0
}

func distanceToNonPositiveRealAxis(center *complexConstExpr) ast.Expr {
	if center == nil {
		return complexZero
	}
	reSign, err := realExprSign(center.Re)
	if err != nil {
		return complexZero
	}
	if reSign >= 0 {
		return complexModulusExpr(center)
	}
	return ast.NewCall("abs", cloneExprAST(center.Im))
}

func distanceToNegativeRealAxisConservative(center *complexConstExpr) ast.Expr {
	if center == nil {
		return complexZero
	}
	reSign, err := realExprSign(center.Re)
	if err != nil {
		return complexZero
	}
	if reSign > 0 {
		return complexModulusExpr(center)
	}
	return ast.NewCall("abs", cloneExprAST(center.Im))
}

func boolString(v bool) string {
	if v {
		return "true"
	}
	return "false"
}
