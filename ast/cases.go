package ast

// Functions defined by cases, and their conditions.
//
// A function by cases is the call piecewise(value, condition, value, condition, ..., otherwise). Its
// value is that of the first condition that holds; the last value, which has no condition, may be
// left out, and the function is then undefined where no condition holds.
//
// A condition is a call as well, so that every walk over a tree visits it: a comparison is the call of
// its sign with two arguments, and a conjunction or a disjunction the call of AndHead or OrHead with
// two or more. No identifier is spelled like one of these heads, so no function of the input can be
// taken for one. They appear only as the conditions of piecewise: the parser reads a comparison
// nowhere else.

// PiecewiseHead is the callee of a function by cases.
const PiecewiseHead = "piecewise"

// The heads of a condition.
const (
	AndHead          = "&&"
	OrHead           = "||"
	LessHead         = "<"
	LessEqualHead    = "<="
	GreaterHead      = ">"
	GreaterEqualHead = ">="
	EqualHead        = "="
	NotEqualHead     = "!="
)

// Case is one case of a function by cases. A nil Condition is that of the last value, which holds
// wherever none before it does.
type Case struct {
	Value     Expr
	Condition Expr
}

// IsPiecewiseCall reports a function by cases.
func IsPiecewiseCall(e Expr) bool {
	c, ok := e.(*CallExpr)
	return ok && c != nil && c.Callee != nil && c.Callee.Name == PiecewiseHead && len(c.Args) >= 2 && IsCondition(c.Args[1])
}

// PiecewiseCases splits a call for which IsPiecewiseCall holds into its cases.
func PiecewiseCases(c *CallExpr) []Case {
	cases := make([]Case, 0, (len(c.Args)+1)/2)
	for i := 0; i < len(c.Args); i += 2 {
		one := Case{Value: c.Args[i]}
		if i+1 < len(c.Args) {
			one.Condition = c.Args[i+1]
		}
		cases = append(cases, one)
	}
	return cases
}

// NewPiecewise is the function with these cases. Only the last may have no condition, and there is
// at least one that has.
func NewPiecewise(cases []Case) *CallExpr {
	args := make([]Expr, 0, 2*len(cases))
	for _, c := range cases {
		args = append(args, c.Value)
		if c.Condition != nil {
			args = append(args, c.Condition)
		}
	}
	return NewCall(PiecewiseHead, args...)
}

// IsComparisonHead reports whether name is a comparison sign.
func IsComparisonHead(name string) bool {
	switch name {
	case LessHead, LessEqualHead, GreaterHead, GreaterEqualHead, EqualHead, NotEqualHead:
		return true
	}
	return false
}

// ComparisonParts splits a comparison into its sign and its two sides.
func ComparisonParts(e Expr) (sign string, left, right Expr, ok bool) {
	c, isCall := e.(*CallExpr)
	if !isCall || c == nil || c.Callee == nil || len(c.Args) != 2 || !IsComparisonHead(c.Callee.Name) {
		return "", nil, nil, false
	}
	return c.Callee.Name, c.Args[0], c.Args[1], true
}

// ConnectiveParts splits a conjunction or a disjunction into its head, AndHead or OrHead, and its
// parts.
func ConnectiveParts(e Expr) (head string, parts []Expr, ok bool) {
	c, isCall := e.(*CallExpr)
	if !isCall || c == nil || c.Callee == nil || c.Callee.Name != AndHead && c.Callee.Name != OrHead {
		return "", nil, false
	}
	return c.Callee.Name, c.Args, true
}

// IsCondition reports a comparison, a conjunction or a disjunction.
func IsCondition(e Expr) bool {
	if _, _, _, ok := ComparisonParts(e); ok {
		return true
	}
	_, _, ok := ConnectiveParts(e)
	return ok
}

// NewConnective joins conditions by head, AndHead or OrHead. A part joined by the same head is taken
// apart, so that a and (b and c) is the one conjunction of three that the printer writes. One
// condition is itself.
func NewConnective(head string, parts ...Expr) Expr {
	flat := make([]Expr, 0, len(parts))
	for _, p := range parts {
		if inner, sub, ok := ConnectiveParts(p); ok && inner == head {
			flat = append(flat, sub...)
			continue
		}
		flat = append(flat, p)
	}
	if len(flat) == 1 {
		return flat[0]
	}
	return NewCall(head, flat...)
}

// NegateCondition is the condition that holds exactly where c does not, for sides that can be
// compared: x < 0 becomes x >= 0, and a conjunction the disjunction of its negated parts.
func NegateCondition(c Expr) Expr {
	if sign, left, right, ok := ComparisonParts(c); ok {
		return NewCall(negatedComparison[sign], left, right)
	}
	head, parts, ok := ConnectiveParts(c)
	if !ok {
		return nil
	}
	out := make([]Expr, len(parts))
	for i, p := range parts {
		out[i] = NegateCondition(p)
	}
	if head == AndHead {
		return NewConnective(OrHead, out...)
	}
	return NewConnective(AndHead, out...)
}

var negatedComparison = map[string]string{
	LessHead: GreaterEqualHead, GreaterEqualHead: LessHead,
	GreaterHead: LessEqualHead, LessEqualHead: GreaterHead,
	EqualHead: NotEqualHead, NotEqualHead: EqualHead,
}

// conditionLinks groups the parts of a conjunction as they are printed. Comparisons that point the
// same way and share the side between them are one chain, 0 < x <= 3; every other part is a group of
// its own.
func conditionLinks(parts []Expr) [][]Expr {
	var groups [][]Expr
	for _, p := range parts {
		if n := len(groups); n > 0 && chains(groups[n-1][len(groups[n-1])-1], p) {
			groups[n-1] = append(groups[n-1], p)
			continue
		}
		groups = append(groups, []Expr{p})
	}
	return groups
}

// chains reports whether a and b are printed as one chain: a < b followed by b <= c.
func chains(a, b Expr) bool {
	signA, _, middleA, okA := ComparisonParts(a)
	signB, middleB, _, okB := ComparisonParts(b)
	return okA && okB && comparisonDirection(signA) != 0 && comparisonDirection(signA) == comparisonDirection(signB) &&
		Format(middleA) == Format(middleB)
}

// comparisonDirection is -1 for < and <=, 1 for > and >=, and 0 for = and !=.
func comparisonDirection(sign string) int {
	switch sign {
	case LessHead, LessEqualHead:
		return -1
	case GreaterHead, GreaterEqualHead:
		return 1
	}
	return 0
}

// conditionStyle is how a condition is printed: its signs, its words and its sides.
type conditionStyle struct {
	sign        func(string) string
	and, or     string
	open, close string
	side        func(Expr) string
}

// format prints a condition. inAnd is whether it stands in a conjunction, where a disjunction is
// parenthesised.
func (s conditionStyle) format(c Expr, inAnd bool) string {
	if sign, left, right, ok := ComparisonParts(c); ok {
		return s.side(left) + " " + s.sign(sign) + " " + s.side(right)
	}
	head, parts, ok := ConnectiveParts(c)
	if !ok {
		return "<?>"
	}
	out := ""
	if head == OrHead {
		for i, p := range parts {
			if i > 0 {
				out += s.or
			}
			out += s.format(p, false)
		}
		if inAnd {
			return s.open + out + s.close
		}
		return out
	}
	for i, group := range conditionLinks(parts) {
		if i > 0 {
			out += s.and
		}
		out += s.format(group[0], true)
		for _, link := range group[1:] {
			sign, _, right, _ := ComparisonParts(link)
			out += " " + s.sign(sign) + " " + s.side(right)
		}
	}
	return out
}

// formatCondition prints a condition in the input syntax.
func formatCondition(c Expr) string {
	return conditionStyle{
		sign: func(sign string) string { return sign },
		and:  " and ", or: " or ", open: "(", close: ")",
		side: func(e Expr) string { return formatInfix(e, precLowest, false) },
	}.format(c, false)
}

var latexComparison = map[string]string{
	LessHead: "<", LessEqualHead: `\le`, GreaterHead: ">", GreaterEqualHead: `\ge`, EqualHead: "=", NotEqualHead: `\neq`,
}

func (p latexPrinter) condition(c Expr) string {
	return conditionStyle{
		sign: func(sign string) string { return latexComparison[sign] },
		and:  ` \text{ and } `, or: ` \text{ or } `, open: `\left(`, close: `\right)`,
		side: func(e Expr) string { return p.format(e, precLowest, false) },
	}.format(c, false)
}

// piecewise prints a function by cases as a cases environment. The brace has no counterpart on the
// right, so as an operand it is parenthesised.
func (p latexPrinter) piecewise(n *CallExpr, parentPrec int) string {
	out := `\begin{cases}`
	for i, c := range PiecewiseCases(n) {
		if i > 0 {
			out += ` \\`
		}
		out += " " + p.format(c.Value, precLowest, false)
		if c.Condition == nil {
			out += ` & \text{otherwise}`
			continue
		}
		out += ` & \text{if } ` + p.condition(c.Condition)
	}
	out += ` \end{cases}`
	if parentPrec > precLowest {
		return `\left(` + out + `\right)`
	}
	return out
}
