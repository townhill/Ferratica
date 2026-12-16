package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math/big"
	"strings"
)

type flowParts struct {
	omega ast.Expr
	phi   ast.Expr
	psi   ast.Expr
}

func flowZeroExpr() ast.Expr {
	return ast.NewNumberLiteral(big.NewRat(0, 1))
}

func flowOneExpr() ast.Expr {
	return ast.NewNumberLiteral(big.NewRat(1, 1))
}

func flowNegOneExpr() ast.Expr {
	return ast.NewNumberLiteral(big.NewRat(-1, 1))
}

func flowIExpr() ast.Expr {
	return ast.NewVariable("i")
}

func flowPiExpr() ast.Expr {
	return ast.NewVariable("pi")
}

func flowTwoPiExpr() ast.Expr {
	return ast.NewMul(ast.NewNumberLiteral(big.NewRat(2, 1)), flowPiExpr())
}

func flowReExpr(expr ast.Expr) ast.Expr {
	return ast.NewCall("re", cloneExprAST(expr))
}

func flowImExpr(expr ast.Expr) ast.Expr {
	return ast.NewCall("im", cloneExprAST(expr))
}

func flowAbsExpr(expr ast.Expr) ast.Expr {
	return ast.NewCall("abs", cloneExprAST(expr))
}

func flowArgExpr(expr ast.Expr) ast.Expr {
	return ast.NewCall("arg", cloneExprAST(expr))
}

func flowLogAbsExpr(expr ast.Expr) ast.Expr {
	return ast.NewCall("log", flowAbsExpr(expr))
}

func flowSquareExpr(expr ast.Expr) ast.Expr {
	return ast.NewPower(cloneExprAST(expr), ast.NewNumberLiteral(big.NewRat(2, 1)))
}

func flowFormatExpr(expr ast.Expr, variable string) string {
	if expr == nil {
		return "0"
	}
	return simplifyStandaloneFormattedExpr(
		normalizeStandaloneExpr(rewriteNeutralElements(cloneExprAST(expr)), variable),
		variable,
	)
}

func flowPositionShift(position, center ast.Expr) ast.Expr {
	return normalizeStandaloneExpr(ast.NewSub(cloneExprAST(position), cloneExprAST(center)), guessStandaloneVariable(position, center))
}

func scaleFlowParts(parts *flowParts, scale ast.Expr, variable string) (*flowParts, error) {
	if parts == nil {
		return nil, fmt.Errorf("nil flow parts")
	}
	if exprDependsOnVariable(scale, variable) {
		return nil, fmt.Errorf("flow scaling must be independent of %s", variable)
	}
	scaleCC, err := evalStandaloneComplexSymbolicExpr(normalizeStandaloneExpr(cloneExprAST(scale), variable))
	if err != nil {
		return nil, fmt.Errorf("unsupported complex scale: %w", err)
	}
	alpha := cloneExprAST(scaleCC.Re)
	beta := cloneExprAST(scaleCC.Im)
	phi := ast.NewSub(
		ast.NewMul(cloneExprAST(alpha), cloneExprAST(parts.phi)),
		ast.NewMul(cloneExprAST(beta), cloneExprAST(parts.psi)),
	)
	psi := ast.NewAdd(
		ast.NewMul(cloneExprAST(beta), cloneExprAST(parts.phi)),
		ast.NewMul(cloneExprAST(alpha), cloneExprAST(parts.psi)),
	)
	return &flowParts{
		omega: ast.NewMul(cloneExprAST(scale), cloneExprAST(parts.omega)),
		phi:   normalizeStandaloneExpr(rewriteNeutralElements(phi), variable),
		psi:   normalizeStandaloneExpr(rewriteNeutralElements(psi), variable),
	}, nil
}

func addFlowParts(left, right *flowParts, variable string) *flowParts {
	return &flowParts{
		omega: normalizeStandaloneExpr(rewriteNeutralElements(ast.NewAdd(cloneExprAST(left.omega), cloneExprAST(right.omega))), variable),
		phi:   normalizeStandaloneExpr(rewriteNeutralElements(ast.NewAdd(cloneExprAST(left.phi), cloneExprAST(right.phi))), variable),
		psi:   normalizeStandaloneExpr(rewriteNeutralElements(ast.NewAdd(cloneExprAST(left.psi), cloneExprAST(right.psi))), variable),
	}
}

func substituteFlowParts(parts *flowParts, variable string, replacement ast.Expr) *flowParts {
	return &flowParts{
		omega: normalizeStandaloneExpr(substituteSymbolAST(cloneExprAST(parts.omega), variable, replacement), variable),
		phi:   normalizeStandaloneExpr(substituteSymbolAST(cloneExprAST(parts.phi), variable, replacement), variable),
		psi:   normalizeStandaloneExpr(substituteSymbolAST(cloneExprAST(parts.psi), variable, replacement), variable),
	}
}

func parseFlowExpr(expr, variable string) (ast.Expr, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return nil, err
	}
	return normalizeStandaloneExpr(parsed, variable), nil
}

func parseFlowVariableExpr(expr string) (string, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	sym, ok := parsed.(*ast.Symbol)
	if !ok || sym == nil || strings.TrimSpace(sym.Name) == "" {
		return "", fmt.Errorf("expected variable symbol, got %q", expr)
	}
	return strings.TrimSpace(sym.Name), nil
}

func expandConformalMapAST(expr ast.Expr, variable string) (ast.Expr, error) {
	switch n := expr.(type) {
	case nil:
		return nil, nil
	case *ast.NumberLiteral, *ast.Symbol, *ast.ComplexLiteral:
		return cloneExprAST(expr), nil
	case *ast.UnaryExpr:
		if n == nil {
			return nil, fmt.Errorf("invalid unary map expression")
		}
		inner, err := expandConformalMapAST(n.Expr, variable)
		if err != nil {
			return nil, err
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: inner}, nil
	case *ast.BinaryExpr:
		if n == nil {
			return nil, fmt.Errorf("invalid binary map expression")
		}
		left, err := expandConformalMapAST(n.Left, variable)
		if err != nil {
			return nil, err
		}
		right, err := expandConformalMapAST(n.Right, variable)
		if err != nil {
			return nil, err
		}
		return &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}, nil
	case *ast.CallExpr:
		if n == nil || n.Callee == nil {
			return nil, fmt.Errorf("invalid map call")
		}
		name := strings.ToLower(strings.TrimSpace(n.Callee.Name))
		switch name {
		case "joukowski":
			if len(n.Args) != 1 {
				return nil, fmt.Errorf("joukowski requires exactly 1 argument")
			}
			arg, err := expandConformalMapAST(n.Args[0], variable)
			if err != nil {
				return nil, err
			}
			return normalizeStandaloneExpr(ast.NewAdd(cloneExprAST(arg), ast.NewDiv(flowOneExpr(), cloneExprAST(arg))), variable), nil
		case "mobius":
			if len(n.Args) != 5 {
				return nil, fmt.Errorf("mobius requires exactly 5 arguments inside flow_map")
			}
			zArg, err := expandConformalMapAST(n.Args[4], variable)
			if err != nil {
				return nil, err
			}
			return normalizeStandaloneExpr(ast.NewDiv(
				ast.NewAdd(ast.NewMul(cloneExprAST(n.Args[0]), cloneExprAST(zArg)), cloneExprAST(n.Args[1])),
				ast.NewAdd(ast.NewMul(cloneExprAST(n.Args[2]), cloneExprAST(zArg)), cloneExprAST(n.Args[3])),
			), variable), nil
		default:
			args := make([]ast.Expr, len(n.Args))
			for i, arg := range n.Args {
				next, err := expandConformalMapAST(arg, variable)
				if err != nil {
					return nil, err
				}
				args[i] = next
			}
			return &ast.CallExpr{Callee: n.Callee, Args: args}, nil
		}
	default:
		return nil, fmt.Errorf("unsupported map expression type %T", expr)
	}
}

func buildFlowParts(expr ast.Expr, variable string) (*flowParts, error) {
	switch n := expr.(type) {
	case nil:
		return nil, fmt.Errorf("nil flow expression")
	case *ast.UnaryExpr:
		if n == nil {
			return nil, fmt.Errorf("invalid unary flow expression")
		}
		switch n.Op {
		case ast.UnaryPlus:
			return buildFlowParts(n.Expr, variable)
		case ast.UnaryMinus:
			parts, err := buildFlowParts(n.Expr, variable)
			if err != nil {
				return nil, err
			}
			return scaleFlowParts(parts, flowNegOneExpr(), variable)
		default:
			return nil, fmt.Errorf("unsupported unary flow operator")
		}
	case *ast.BinaryExpr:
		if n == nil {
			return nil, fmt.Errorf("invalid binary flow expression")
		}
		switch n.Op {
		case ast.BinaryAdd:
			left, err := buildFlowParts(n.Left, variable)
			if err != nil {
				return nil, err
			}
			right, err := buildFlowParts(n.Right, variable)
			if err != nil {
				return nil, err
			}
			return addFlowParts(left, right, variable), nil
		case ast.BinarySub:
			left, err := buildFlowParts(n.Left, variable)
			if err != nil {
				return nil, err
			}
			right, err := buildFlowParts(n.Right, variable)
			if err != nil {
				return nil, err
			}
			right, err = scaleFlowParts(right, flowNegOneExpr(), variable)
			if err != nil {
				return nil, err
			}
			return addFlowParts(left, right, variable), nil
		case ast.BinaryMul:
			if !exprDependsOnVariable(n.Left, variable) {
				right, err := buildFlowParts(n.Right, variable)
				if err != nil {
					return nil, err
				}
				return scaleFlowParts(right, n.Left, variable)
			}
			if !exprDependsOnVariable(n.Right, variable) {
				left, err := buildFlowParts(n.Left, variable)
				if err != nil {
					return nil, err
				}
				return scaleFlowParts(left, n.Right, variable)
			}
			return nil, fmt.Errorf("unsupported nonlinear flow product")
		case ast.BinaryDiv:
			if !exprDependsOnVariable(n.Right, variable) {
				left, err := buildFlowParts(n.Left, variable)
				if err != nil {
					return nil, err
				}
				return scaleFlowParts(left, ast.NewDiv(flowOneExpr(), cloneExprAST(n.Right)), variable)
			}
			return nil, fmt.Errorf("unsupported flow quotient with variable-dependent denominator")
		default:
			return nil, fmt.Errorf("unsupported flow binary operator")
		}
	case *ast.CallExpr:
		if n == nil || n.Callee == nil {
			return nil, fmt.Errorf("invalid flow call")
		}
		name := strings.ToLower(strings.TrimSpace(n.Callee.Name))
		switch name {
		case "complex_potential":
			if len(n.Args) != 2 {
				return nil, fmt.Errorf("complex_potential requires exactly 2 arguments")
			}
			return buildFlowParts(n.Args[0], variable)
		case "superpose_flows":
			if len(n.Args) == 0 {
				return nil, fmt.Errorf("superpose_flows requires at least 1 argument")
			}
			var total *flowParts
			for _, arg := range n.Args {
				next, err := buildFlowParts(arg, variable)
				if err != nil {
					return nil, err
				}
				if total == nil {
					total = next
					continue
				}
				total = addFlowParts(total, next, variable)
			}
			return total, nil
		case "uniform_flow":
			if len(n.Args) != 3 {
				return nil, fmt.Errorf("uniform_flow requires exactly 3 arguments")
			}
			U := cloneExprAST(n.Args[0])
			alpha := cloneExprAST(n.Args[1])
			position := cloneExprAST(n.Args[2])
			cosAlpha := ast.NewCall("cos", cloneExprAST(alpha))
			sinAlpha := ast.NewCall("sin", cloneExprAST(alpha))
			omega := ast.NewMul(
				cloneExprAST(U),
				ast.NewMul(
					ast.NewCall("exp", ast.NewMul(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: flowIExpr()}, cloneExprAST(alpha))),
					cloneExprAST(position),
				),
			)
			phi := ast.NewMul(
				cloneExprAST(U),
				ast.NewAdd(
					ast.NewMul(cosAlpha, flowReExpr(position)),
					ast.NewMul(sinAlpha, flowImExpr(position)),
				),
			)
			psi := ast.NewMul(
				cloneExprAST(U),
				ast.NewSub(
					ast.NewMul(ast.NewCall("cos", cloneExprAST(alpha)), flowImExpr(position)),
					ast.NewMul(ast.NewCall("sin", cloneExprAST(alpha)), flowReExpr(position)),
				),
			)
			return &flowParts{omega: omega, phi: normalizeStandaloneExpr(phi, variable), psi: normalizeStandaloneExpr(psi, variable)}, nil
		case "source_flow", "sink_flow":
			if len(n.Args) != 3 {
				return nil, fmt.Errorf("%s requires exactly 3 arguments", name)
			}
			k := cloneExprAST(n.Args[0])
			if name == "sink_flow" {
				k = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: k}
			}
			shift := flowPositionShift(n.Args[2], n.Args[1])
			coeff := ast.NewDiv(k, flowTwoPiExpr())
			return &flowParts{
				omega: normalizeStandaloneExpr(ast.NewMul(cloneExprAST(coeff), ast.NewCall("log", cloneExprAST(shift))), variable),
				phi:   normalizeStandaloneExpr(ast.NewMul(cloneExprAST(coeff), flowLogAbsExpr(shift)), variable),
				psi:   normalizeStandaloneExpr(ast.NewMul(cloneExprAST(coeff), flowArgExpr(shift)), variable),
			}, nil
		case "vortex_flow":
			if len(n.Args) != 3 {
				return nil, fmt.Errorf("vortex_flow requires exactly 3 arguments")
			}
			coeff := ast.NewDiv(cloneExprAST(n.Args[0]), flowTwoPiExpr())
			shift := flowPositionShift(n.Args[2], n.Args[1])
			omega := ast.NewMul(
				&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: flowIExpr()},
				ast.NewMul(cloneExprAST(coeff), ast.NewCall("log", cloneExprAST(shift))),
			)
			return &flowParts{
				omega: normalizeStandaloneExpr(omega, variable),
				phi:   normalizeStandaloneExpr(ast.NewMul(cloneExprAST(coeff), flowArgExpr(shift)), variable),
				psi: normalizeStandaloneExpr(
					&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewMul(cloneExprAST(coeff), flowLogAbsExpr(shift))},
					variable,
				),
			}, nil
		case "doublet_flow":
			if len(n.Args) != 3 {
				return nil, fmt.Errorf("doublet_flow requires exactly 3 arguments")
			}
			k := cloneExprAST(n.Args[0])
			shift := flowPositionShift(n.Args[2], n.Args[1])
			den := flowSquareExpr(flowAbsExpr(shift))
			return &flowParts{
				omega: normalizeStandaloneExpr(ast.NewDiv(cloneExprAST(k), cloneExprAST(shift)), variable),
				phi:   normalizeStandaloneExpr(ast.NewDiv(ast.NewMul(cloneExprAST(k), flowReExpr(shift)), cloneExprAST(den)), variable),
				psi: normalizeStandaloneExpr(
					ast.NewDiv(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewMul(cloneExprAST(k), flowImExpr(shift))}, den),
					variable,
				),
			}, nil
		case "cylinder_flow":
			if len(n.Args) != 4 {
				return nil, fmt.Errorf("cylinder_flow requires exactly 4 arguments")
			}
			a := cloneExprAST(n.Args[0])
			U := cloneExprAST(n.Args[1])
			shift := flowPositionShift(n.Args[3], n.Args[2])
			a2 := flowSquareExpr(a)
			den := flowSquareExpr(flowAbsExpr(shift))
			omega := ast.NewMul(
				cloneExprAST(U),
				ast.NewAdd(cloneExprAST(shift), ast.NewDiv(cloneExprAST(a2), cloneExprAST(shift))),
			)
			phi := ast.NewMul(
				cloneExprAST(U),
				ast.NewAdd(
					flowReExpr(shift),
					ast.NewDiv(ast.NewMul(cloneExprAST(a2), flowReExpr(shift)), cloneExprAST(den)),
				),
			)
			psi := ast.NewMul(
				cloneExprAST(U),
				ast.NewSub(
					flowImExpr(shift),
					ast.NewDiv(ast.NewMul(cloneExprAST(a2), flowImExpr(shift)), cloneExprAST(den)),
				),
			)
			return &flowParts{omega: normalizeStandaloneExpr(omega, variable), phi: normalizeStandaloneExpr(phi, variable), psi: normalizeStandaloneExpr(psi, variable)}, nil
		case "flow_map":
			if len(n.Args) != 3 {
				return nil, fmt.Errorf("flow_map requires exactly 3 arguments")
			}
			sourceVar, err := parseFlowVariableExpr(formatExpr(n.Args[2]))
			if err != nil {
				return nil, err
			}
			base, err := buildFlowParts(n.Args[0], sourceVar)
			if err != nil {
				return nil, err
			}
			mapAST, err := expandConformalMapAST(n.Args[1], sourceVar)
			if err != nil {
				return nil, err
			}
			return substituteFlowParts(base, sourceVar, mapAST), nil
		default:
			return nil, fmt.Errorf("unsupported flow expression %s", n.Callee.Name)
		}
	default:
		return nil, fmt.Errorf("unsupported flow expression type %T", expr)
	}
}

func rawPotentialAST(expr, variable string) (ast.Expr, error) {
	parsed, err := parseFlowExpr(expr, variable)
	if err != nil {
		return nil, err
	}
	if parts, err := buildFlowParts(parsed, variable); err == nil {
		return parts.omega, nil
	}
	return parsed, nil
}

func ComplexPotentialString(expr, variable string) (string, error) {
	potential, err := rawPotentialAST(expr, variable)
	if err != nil {
		return "", err
	}
	return flowFormatExpr(potential, variable), nil
}

func VelocityFromPotentialString(expr, variable string) (string, error) {
	potential, err := rawPotentialAST(expr, variable)
	if err != nil {
		return "", err
	}
	return DifferentiateString(flowFormatExpr(potential, variable), variable)
}

func StreamFunctionString(expr, variable string) (string, error) {
	parsed, err := parseFlowExpr(expr, variable)
	if err != nil {
		return "", err
	}
	parts, err := buildFlowParts(parsed, variable)
	if err != nil {
		return "", err
	}
	return flowFormatExpr(parts.psi, variable), nil
}

func VelocityPotentialString(expr, variable string) (string, error) {
	parsed, err := parseFlowExpr(expr, variable)
	if err != nil {
		return "", err
	}
	parts, err := buildFlowParts(parsed, variable)
	if err != nil {
		return "", err
	}
	return flowFormatExpr(parts.phi, variable), nil
}

func UniformFlowString(UExpr, alphaExpr, variableExpr string) (string, error) {
	return ComplexPotentialString("uniform_flow("+UExpr+", "+alphaExpr+", "+variableExpr+")", guessStandaloneVariable(ast.NewVariable(strings.TrimSpace(variableExpr))))
}

func SourceFlowString(kExpr, z0Expr, variableExpr string) (string, error) {
	return ComplexPotentialString("source_flow("+kExpr+", "+z0Expr+", "+variableExpr+")", guessStandaloneVariable(ast.NewVariable(strings.TrimSpace(variableExpr))))
}

func SinkFlowString(kExpr, z0Expr, variableExpr string) (string, error) {
	return ComplexPotentialString("sink_flow("+kExpr+", "+z0Expr+", "+variableExpr+")", guessStandaloneVariable(ast.NewVariable(strings.TrimSpace(variableExpr))))
}

func VortexFlowString(kExpr, z0Expr, variableExpr string) (string, error) {
	return ComplexPotentialString("vortex_flow("+kExpr+", "+z0Expr+", "+variableExpr+")", guessStandaloneVariable(ast.NewVariable(strings.TrimSpace(variableExpr))))
}

func DoubletFlowString(kExpr, z0Expr, variableExpr string) (string, error) {
	return ComplexPotentialString("doublet_flow("+kExpr+", "+z0Expr+", "+variableExpr+")", guessStandaloneVariable(ast.NewVariable(strings.TrimSpace(variableExpr))))
}

func SuperposeFlowsString(exprs ...string) (string, error) {
	if len(exprs) == 0 {
		return "", fmt.Errorf("superpose_flows requires at least 1 argument")
	}
	args := make([]string, len(exprs))
	copy(args, exprs)
	variable := "z"
	joined := "superpose_flows(" + strings.Join(args, ", ") + ")"
	return ComplexPotentialString(joined, variable)
}

func FlowMapString(expr, mapExpr, variable string) (string, error) {
	return ComplexPotentialString("flow_map("+expr+", "+mapExpr+", "+variable+")", variable)
}

func CylinderFlowString(aExpr, UExpr, cExpr, variableExpr string) (string, error) {
	return ComplexPotentialString("cylinder_flow("+aExpr+", "+UExpr+", "+cExpr+", "+variableExpr+")", guessStandaloneVariable(ast.NewVariable(strings.TrimSpace(variableExpr))))
}

func JoukowskiString(expr string) (string, error) {
	parsed, err := parseFlowExpr("joukowski("+expr+")", "z")
	if err != nil {
		return "", err
	}
	call, _ := parsed.(*ast.CallExpr)
	if call == nil || len(call.Args) != 1 {
		return "", fmt.Errorf("invalid joukowski expression")
	}
	expanded, err := expandConformalMapAST(call, "z")
	if err != nil {
		return "", err
	}
	return flowFormatExpr(expanded, "z"), nil
}

func JoukowskiInverseString(expr string) (string, error) {
	arg, err := parseFlowExpr(expr, "z")
	if err != nil {
		return "", err
	}
	discriminant := ast.NewSub(flowSquareExpr(arg), ast.NewNumberLiteral(big.NewRat(4, 1)))
	sqrtDisc := ast.NewCall("sqrt", discriminant)
	branch1 := ast.NewDiv(ast.NewAdd(cloneExprAST(arg), cloneExprAST(sqrtDisc)), ast.NewNumberLiteral(big.NewRat(2, 1)))
	branch2 := ast.NewDiv(ast.NewSub(cloneExprAST(arg), cloneExprAST(sqrtDisc)), ast.NewNumberLiteral(big.NewRat(2, 1)))
	return "[" + flowFormatExpr(branch1, "z") + ", " + flowFormatExpr(branch2, "z") + "]", nil
}
