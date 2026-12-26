package cmd

import (
	"strings"

	"ferratica/polynomial"

	"github.com/spf13/cobra"
)

// dsolveSystemHelp is the part of the long help of dsolve about systems.
const dsolveSystemHelp = `With --vars the arguments are the equations of a linear system with constant coefficients, followed by the variable, and --vars names the unknown functions in order:
  ferratica dsolve "x' = 3*x - 4*y" "y' = x - y" t --vars x,y
  x(t) = C1*(2*t*exp(t) + exp(t)) - 4*C2*t*exp(t)
  y(t) = C1*t*exp(t) + C2*(-2*t*exp(t) + exp(t))
"solutions" then holds one object with an expression for each function. The forcing terms may
be sums of polynomials times exponentials, sines and cosines. A condition is on a function
itself, --ic "x(0) = 1", or on a derivative below its highest one:
  ferratica dsolve "x'' = y" "y'' = x" t --vars x,y
  x(t) = C1*exp(t) + C2*exp(-t) + C3*cos(t) + C4*sin(t)
  y(t) = C1*exp(t) + C2*exp(-t) - C3*cos(t) - C4*sin(t)
A system whose equations do not determine the highest derivatives is "unsupported".
The coefficients may hold symbols, which stand for real numbers:
  ferratica dsolve "x' = a*y" "y' = -a*x" t --vars x,y
  x(t) = C1*cos(a*t) + C2*sin(a*t)
  y(t) = C2*cos(a*t) - C1*sin(a*t)
What the solution needs of them is printed as a note and listed in the JSON field conditions. Where
their signs decide between exponentials and oscillations, --assume settles it; otherwise the
solution is for the condition shown. With symbols, all conditions --ic must be at one point.`

// dsolveSystemOp is dsolve with --vars: a system of differential equations.
func dsolveSystemOp(cmd *cobra.Command, args []string, out *algebraJSON) error {
	varsFlag, _ := cmd.Flags().GetString("vars")
	functions := splitVarsFlag(varsFlag)
	if len(functions) == 0 {
		return badInput("--vars names no function: give them as --vars x,y")
	}
	if len(args) < 2 {
		return badInput("with --vars give the equations and then the variable: dsolve \"x' = y\" \"y' = -x\" t --vars x,y")
	}
	equations, variable := args[:len(args)-1], strings.TrimSpace(args[len(args)-1])
	if err := needVar(append(append([]string(nil), functions...), variable)...); err != nil {
		return err
	}
	if err := refuseCases("dsolve --vars", equations); err != nil {
		return err
	}
	for _, eq := range equations {
		if len(polynomial.EquationSides(eq)) > 2 {
			return badInput("more than one = in %s", quoteBrief(eq))
		}
	}
	conditions, _ := cmd.Flags().GetStringArray("ic")
	if len(out.Assumptions) > 0 {
		polynomial.ForgetAssumptions(append(append([]string(nil), functions...), variable)...)
		equations = append([]string(nil), equations...)
		for i, eq := range equations {
			equations[i] = polynomial.AssumedValuesInEquation(eq)
		}
	}
	res, err := polynomial.DSolveLinearSystemString(equations, functions, variable, conditions)
	if err != nil {
		return err
	}
	constants := res.Constants
	if constants == nil {
		constants = []string{}
	}
	out.Variables, out.Constants, out.Family, out.Order = res.Functions, constants, res.Type, &res.Order
	if len(res.Conditions) > 0 {
		out.Conditions = res.Conditions
	}
	out.Solutions = []orderedValues{{keys: res.Functions, values: res.Solutions}}
	lines := make([]string, len(res.Solutions))
	for i, s := range res.Solutions {
		lines[i] = res.Functions[i] + "(" + variable + ") = " + s
	}
	out.Result = "[" + strings.Join(lines, ", ") + "]"
	out.Text = strings.Join(lines, "\n") + definiteNote(out.Result, res.Conditions, "")
	return nil
}
