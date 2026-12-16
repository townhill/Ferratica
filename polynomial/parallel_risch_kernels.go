package polynomial

import (
	"sort"

	"ferratica/ast"
)

type KernelKind int

const (
	KernelBaseVar KernelKind = iota
	KernelCall
	KernelNonIntegerPower
)

type Kernel struct {
	Key  string
	Expr ast.Expr
	Kind KernelKind
}

// HarvestKernels traverses expr and collects unique "kernel" subexpressions.
//
// For this project, a kernel is a subexpression that typically introduces a new
// transcendental/algebraic dependency in the Risch–Norman sense. For Step A of
// para.md, we conservatively include:
// - the base variable (e.g. x),
// - all function calls (exp/log/sqrt/sin/cos/...), and
// - power expressions with non-integer exponents (e.g. x^(1/2), x^x).
//
// Uniqueness is determined by ast.FormatS(node).
func HarvestKernels(expr ast.Expr, baseVar string) []Kernel {
	if expr == nil {
		return nil
	}

	seen := make(map[string]Kernel, 16)
	add := func(node ast.Expr, kind KernelKind) {
		if node == nil {
			return
		}
		key := ast.FormatS(node)
		if _, ok := seen[key]; ok {
			return
		}
		seen[key] = Kernel{Key: key, Expr: node, Kind: kind}
	}

	var walk func(e ast.Expr)
	walk = func(e ast.Expr) {
		if e == nil {
			return
		}
		switch n := e.(type) {
		case *ast.Symbol:
			if n != nil && n.Name == baseVar {
				add(n, KernelBaseVar)
			}
		case *ast.CallExpr:
			add(n, KernelCall)
			for _, a := range n.Args {
				walk(a)
			}
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryPow && !isIntegerLiteral(n.Right) {
				add(n, KernelNonIntegerPower)
			}
			walk(n.Left)
			walk(n.Right)
		case *ast.UnaryExpr:
			walk(n.Expr)
		default:
			// Includes NumberLiteral and ComplexLiteral; no kernels.
		}
	}

	walk(expr)

	out := make([]Kernel, 0, len(seen))
	for _, k := range seen {
		out = append(out, k)
	}
	sort.Slice(out, func(i, j int) bool { return out[i].Key < out[j].Key })
	return out
}

func isIntegerLiteral(e ast.Expr) bool {
	n, ok := e.(*ast.NumberLiteral)
	if !ok || n == nil || n.Value == nil {
		return false
	}
	return n.Value.IsInt()
}
