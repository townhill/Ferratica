package polynomial

import "math/big"

// FibonacciString returns the exact Fibonacci number F_n.
func FibonacciString(nExpr string) (string, error) {
	n, err := parseNonNegativeIntBigExpr(nExpr, "fibonacci index")
	if err != nil {
		return "", err
	}
	return fibonacciBig(n).String(), nil
}

// FibonacciDividesString reports whether F_n divides F_m.
func FibonacciDividesString(mExpr, nExpr string) (string, error) {
	m, err := parseNonNegativeIntBigExpr(mExpr, "fibonacci_divides target index")
	if err != nil {
		return "", err
	}
	n, err := parsePositiveIntBigExpr(nExpr, "fibonacci_divides divisor index")
	if err != nil {
		return "", err
	}
	switch n.Cmp(big.NewInt(2)) {
	case -1:
		return "true (F_" + n.String() + " = 1 divides every Fibonacci number)", nil
	case 0:
		return "true (F_2 = 1 divides every Fibonacci number)", nil
	}
	if new(big.Int).Mod(m, n).Sign() == 0 {
		return "true (because " + n.String() + " divides " + m.String() + ", so F_" + n.String() + " divides F_" + m.String() + ")", nil
	}
	return "false (because " + n.String() + " does not divide " + m.String() + ", so F_" + n.String() + " does not divide F_" + m.String() + ")", nil
}

// FibonacciMultipleClassesString reports which indices m satisfy F_n | F_m.
func FibonacciMultipleClassesString(nExpr string) (string, error) {
	n, err := parsePositiveIntBigExpr(nExpr, "fibonacci_multiple_classes index")
	if err != nil {
		return "", err
	}
	if n.Cmp(big.NewInt(1)) == 0 {
		return "all m >= 0 (F_1 = 1)", nil
	}
	if n.Cmp(big.NewInt(2)) == 0 {
		return "all m >= 0 (F_2 = 1)", nil
	}
	return "m ≡ 0 (mod " + n.String() + ")", nil
}

func fibonacciBig(n *big.Int) *big.Int {
	if n == nil || n.Sign() <= 0 {
		return big.NewInt(0)
	}
	a := big.NewInt(0)
	b := big.NewInt(1)
	for i := n.BitLen() - 1; i >= 0; i-- {
		twoB := new(big.Int).Lsh(new(big.Int).Set(b), 1)
		twoB.Sub(twoB, a)
		d := new(big.Int).Mul(a, twoB)
		e := new(big.Int).Mul(a, a)
		e.Add(e, new(big.Int).Mul(b, b))
		if n.Bit(i) == 0 {
			a = d
			b = e
			continue
		}
		a = e
		b = new(big.Int).Add(d, e)
	}
	return a
}
