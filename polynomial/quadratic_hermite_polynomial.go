package polynomial

import "fmt"

// quadraticHermiteDivRem uses polynomial degree as its termination measure.
func quadraticHermiteDivRem(p, den *PolyOverField) (*PolyOverField, *PolyOverField) {
	quotient := NewPolyOverFieldZero()
	for !p.IsZero() && p.Degree() >= den.Degree() {
		term := NewPolyOverFieldMonomial(p.Var, p.LeadingCoeff().Div(den.LeadingCoeff()).Simplify(), p.Degree()-den.Degree())
		quotient = quotient.Add(term)
		p = p.Sub(den.Mul(term))
	}
	return quotient, p
}

// reduceQuadraticPolynomialOverRoot applies the degree-decreasing identity
// D(x^(n-1)y)=(n*a*x^n+(n-1/2)*b*x^(n-1)+(n-1)*c*x^(n-2))/y.
// It returns algebraic terms and the residual constant multiplying 1/y.
func reduceQuadraticPolynomialOverRoot(quotient *PolyOverField, a, b, c *RationalFunc, variable, y string, display func(*RationalFunc) string) ([]string, *RationalFunc) {
	parts := []string{}
	for !quotient.IsZero() && quotient.Degree() >= 1 {
		n := quotient.Degree()
		k := quotient.LeadingCoeff().Div(a.Mul(NewRationalFuncFromInt(n))).Simplify()
		parts = append(parts, fmt.Sprintf("(%s)*%s*%s", display(k), formatIntegerPower(variable, int64(n-1)), y))
		deriv := NewPolyOverFieldMonomial(variable, a.Mul(NewRationalFuncFromInt(n)), n)
		deriv = deriv.Add(NewPolyOverFieldMonomial(variable, b.Mul(NewRationalFuncFromInt(2*n-1)).Div(NewRationalFuncFromInt(2)), n-1))
		if n >= 2 {
			deriv = deriv.Add(NewPolyOverFieldMonomial(variable, c.Mul(NewRationalFuncFromInt(n-1)), n-2))
		}
		quotient = quotient.Sub(deriv.Mul(NewPolyOverFieldMonomial(variable, k, 0)))
	}

	return parts, coeffAtPolyOverField(quotient, 0)
}

// reduceQuadraticAffinePole reduces the proper rational coefficient
// p/den at the proved pole den=lc*(x-root)^m. The remaining terms are a
// constant over y and a simple pole over (x-root)*y.
func reduceQuadraticAffinePole(p, den *PolyOverField, root, a, b, c *RationalFunc, variable, y string, display func(*RationalFunc) string) ([]string, *RationalFunc, *RationalFunc) {
	// Hermite reduction at u=x-root, including ramified (Q(root)=0) poles.
	parts := []string{}
	constant := NewRationalFuncFromInt(0)
	var simplePole *RationalFunc
	if !p.IsZero() {
		m := den.Degree()
		shifted := NewPolyOverFieldZero()
		linear := NewPolyOverFieldMonomial(variable, NewRationalFuncFromInt(1), 1).Add(NewPolyOverFieldMonomial(variable, root, 0))
		for j := p.Degree(); j >= 0; j-- {
			shifted = shifted.Mul(linear).Add(NewPolyOverFieldMonomial(variable, coeffAtPolyOverField(p, j), 0))
		}
		cs := make([]*RationalFunc, m+1)
		for j := range cs {
			cs[j] = NewRationalFuncFromInt(0)
		}
		for j := 0; j <= shifted.Degree(); j++ {
			cs[m-j] = coeffAtPolyOverField(shifted, j).Div(den.LeadingCoeff()).Simplify()
		}
		q0 := a.Mul(root).Mul(root).Add(b.Mul(root)).Add(c).Simplify()
		q1 := a.Mul(root).Mul(NewRationalFuncFromInt(2)).Add(b).Simplify()
		poleBase := fmt.Sprintf("(%s-(%s))", variable, display(root))
		for j := m; j >= 1; j-- {
			if cs[j].IsZero() {
				continue
			}
			if q0.IsZero() {
				// D(y/u^j)=((1-j)*a/u^(j-1)+(1/2-j)*q1/u^j)/y.
				k := cs[j].Div(q1.Mul(NewRationalFuncFromInt(1 - 2*j)).Div(NewRationalFuncFromInt(2))).Simplify()
				parts = append(parts, fmt.Sprintf("(%s)*%s/%s", display(k), y, formatIntegerPower(poleBase, int64(j))))
				cs[j-1] = cs[j-1].Sub(k.Mul(a).Mul(NewRationalFuncFromInt(1 - j))).Simplify()
			} else if j >= 2 {
				// D(y/u^(j-1))=((2-j)*a/u^(j-2)+(3/2-j)*q1/u^(j-1)-(j-1)*q0/u^j)/y.
				k := cs[j].Div(q0.Mul(NewRationalFuncFromInt(j - 1))).Simplify()
				parts = append(parts, fmt.Sprintf("(%s)*%s/%s", display(k.Neg()), y, formatIntegerPower(poleBase, int64(j-1))))
				cs[j-1] = cs[j-1].Add(k.Mul(q1).Mul(NewRationalFuncFromInt(3 - 2*j)).Div(NewRationalFuncFromInt(2))).Simplify()
				cs[j-2] = cs[j-2].Add(k.Mul(a).Mul(NewRationalFuncFromInt(2 - j))).Simplify()
			} else {
				simplePole = cs[1]
			}
		}
		constant = constant.Add(cs[0]).Simplify()
	}

	return parts, constant, simplePole
}
