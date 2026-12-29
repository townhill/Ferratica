package program

import (
	"context"
	"errors"
	"fmt"
	"maps"
	"sync"

	"ferratica/ast"
)

// Engine is what the language needs of the program around it.
type Engine interface {
	// IsCommand reports the name of a command, such as diff or factor.
	IsCommand(name string) bool
	// Reserved is the reason that name cannot be defined, "" when it can.
	Reserved(name string) string
	// Variables are the places of the arguments of a command that name a variable and are no values: 1 for diff(f, x).
	Variables(name string, args []string) []int
	// IsOption reports an argument that is the name of an option of the command.
	IsOption(name, arg string) bool
	// Run runs name(args...).
	Run(ctx context.Context, name string, args []string) (Answer, error)
	// Simplify simplifies an expression. conditions are what the input needs for its value.
	Simplify(ctx context.Context, expr string) (result string, conditions []string, err error)
	// ReadFile returns the text of a program that load names, and the name for its places.
	ReadFile(name, from string) (text, file string, err error)
}

// Answer is the answer of a command. Detail is passed on in the Outcome.
type Answer struct {
	Result     string
	Conditions []string
	Detail     any
}

// Limits of one line of the shell or one statement of a file.
const (
	MaxSteps = 200000
	MaxDepth = 1000 // calls of functions inside each other
	maxLoads = 20   // files inside each other
)

// Session holds the definitions of a shell or of one run of a file.
type Session struct {
	mu     sync.Mutex // of the writes to defs
	engine Engine
	defs   map[string]*Definition
	last   ast.Expr // the value of %
	noLast string   // why % has no value
	// lastGiven is the text of an exact expression whose value % is, when the shell showed only its digits.
	lastGiven string
}

func NewSession(engine Engine) *Session {
	return &Session{engine: engine, defs: map[string]*Definition{}, noLast: "there is no result yet"}
}

// Copy is a session with the same definitions, to go on with when an evaluation that was stopped is left behind. The evaluation
// defines nothing more: write refuses it.
func (s *Session) Copy() *Session {
	s.mu.Lock()
	defer s.mu.Unlock()
	return &Session{engine: s.engine, defs: maps.Clone(s.defs), noLast: "the last evaluation was stopped"}
}

// write changes the definitions, unless the evaluation was stopped.
func (v *evaluation) write(change func()) error {
	v.mu.Lock()
	defer v.mu.Unlock()
	if err := v.stopped(); err != nil {
		return err
	}
	change()
	return nil
}

// SetLast makes the result of a line that the language did not run the value of %.
func (s *Session) SetLast(result string) {
	s.lastGiven = ""
	if e, err := parseResult(result); err == nil {
		s.last, s.noLast = e, ""
		return
	}
	s.last, s.noLast = nil, "the last result is no expression"
}

// SetLastValueOf makes the exact value of expr the value of %, for a line whose decimal digits the shell has shown.
func (s *Session) SetLastValueOf(expr string) { s.last, s.lastGiven = nil, expr }

// NoExpression is the error of Engine.Run for an answer that is a text, such as that an integral is undecided. As a statement of its
// own the command has this text as its result; inside an expression it is an error.
type NoExpression struct{ Text string }

func (e *NoExpression) Error() string { return e.Text }

// Outcome is the answer to a statement.
type Outcome struct {
	Pos        Pos
	Source     string        // the statement
	Definition *Definition   // of a := ... and f(x) := ...
	Listed     []*Definition // of definitions()
	Command    string        // the command that the whole statement is, with its Arguments
	Arguments  []string
	Value      ast.Expr // nil when the result is no expression
	Result     string   // "" when there is nothing to show
	Conditions []string
	Detail     any // of Engine.Run
	Message    string
}

// evaluation is one run: its limits, and what the shell stopped.
type evaluation struct {
	*Session
	ctx   context.Context
	steps int
	depth int
	loads int
	// open are the undecided conditions whose branches are being evaluated. running has, for each call of a function that is being
	// evaluated, how many there were when it began: a function that calls itself with more of them would never end.
	open    []ast.Expr
	running map[string][]int
	// defining: a right side with parameters is evaluated, so that a call may have to wait for their values.
	defining   bool
	conditions []string
}

func (s *Session) newEvaluation(ctx context.Context) *evaluation {
	return &evaluation{Session: s, ctx: ctx, running: map[string][]int{}}
}

// ErrStopped is the error of an evaluation that was interrupted.
var ErrStopped = errors.New("stopped; the definitions made before are kept")

// ErrTime is the error of an evaluation that reached its time limit.
var ErrTime = errors.New("stopped at the time limit")

func (v *evaluation) stopped() error {
	switch v.ctx.Err() {
	case nil:
		return nil
	case context.DeadlineExceeded:
		return ErrTime
	}
	return ErrStopped
}

// step counts the work of a program.
func (v *evaluation) step() error {
	if err := v.stopped(); err != nil {
		return err
	}
	if v.steps++; v.steps > MaxSteps {
		return fmt.Errorf("stopped after %d steps: a loop or a recursion does not end, or is too long", MaxSteps)
	}
	return nil
}

// undecided is the error of a condition that is neither true nor false.
type undecided struct{ condition ast.Expr }

func (e *undecided) Error() string {
	return fmt.Sprintf("the condition %s is not decided: it needs numbers, or assumptions about its symbols", ast.Format(e.condition))
}
