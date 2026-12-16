package ast

import "math/big"

const defaultComplexPrec = 128

// ComplexLiteral represents a complex number a + bi with big.Float components.
type ComplexLiteral struct {
	Real *big.Float
	Imag *big.Float
}

func NewComplex(real, imag *big.Float) *ComplexLiteral {
	c := &ComplexLiteral{
		Real: new(big.Float).SetPrec(defaultComplexPrec),
		Imag: new(big.Float).SetPrec(defaultComplexPrec),
	}
	if real != nil {
		c.Real.Copy(real)
	} else {
		c.Real.SetFloat64(0)
	}
	if imag != nil {
		c.Imag.Copy(imag)
	} else {
		c.Imag.SetFloat64(0)
	}
	return c
}

func (c *ComplexLiteral) exprNode() {}

func (c *ComplexLiteral) IsZero() bool {
	if c == nil {
		return false
	}
	return (c.Real == nil || c.Real.Sign() == 0) && (c.Imag == nil || c.Imag.Sign() == 0)
}

func (c *ComplexLiteral) IsOne() bool {
	if c == nil {
		return false
	}
	ones := big.NewFloat(1).SetPrec(defaultComplexPrec)
	if c.Real == nil || c.Real.Cmp(ones) != 0 {
		return false
	}
	return c.Imag == nil || c.Imag.Sign() == 0
}
