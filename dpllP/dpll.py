def setLiteral(formula, literal):
    # clauses with the literal are satisfied, so they disappear
    # clauses with the opposite literal just lose it
    newFormula = []
    for clause in formula:
        if literal in clause:
            continue
        newClause = clause.copy()
        newClause.discard(-literal)
        newFormula.append(newClause)
    return newFormula


def findUnitClause(formula):
    for clause in formula:
        if len(clause) == 1:
            return next(iter(clause))
    return None


def findPureLiteral(formula):
    literals = set()
    for clause in formula:
        literals.update(clause)

    for literal in literals:
        if -literal not in literals:
            return literal
    return None


def hasEmptyClause(formula):
    for clause in formula:
        if len(clause) == 0:
            return True
    return False


def solve(formula, assignment=None):
    assignment = {} if assignment is None else assignment.copy()

    # simplify until nothing else can be propagated
    while True:
        if hasEmptyClause(formula):
            return None
        if len(formula) == 0:
            return assignment

        literal = findUnitClause(formula)
        if literal is None:
            literal = findPureLiteral(formula)
        if literal is None:
            break

        assignment[abs(literal)] = literal > 0
        formula = setLiteral(formula, literal)

    # nothing left to simplify, so guess a variable and try both values
    literal = next(iter(formula[0]))
    for choice in (literal, -literal):
        newAssignment = assignment.copy()
        newAssignment[abs(choice)] = choice > 0

        result = solve(setLiteral(formula, choice), newAssignment)
        if result is not None:
            return result

    return None


def main():

    # SAT 
    #formula = [{1}, {2, 3}, {-2, 4}]
    #formula = [{1, -2}, {2, 3}, {-3, 4}, {1, 4}]
    #formula = [{1, 2}, {-1, 3}, {-3, 4}, {4, 5}]

    #UNSAT
    #formula = [{1}, {-1}]
    #formula = [{1}, {2}, {-1}, {-2}]
    #formula = [{1, 2}, {-1}, {-2}]

    # UNDETERMINED 
    #formula = [{1, 2}, {-1, 3}]
    #formula = [{1, 2}, {-1, 3}, {-2, 4}]
    #formula = [{1, 2, 3}, {-1, 4}, {-2, 5}]

    formula = [{1, 2}, {-1, 3}, {-3, 4}, {4, 5}]

    result = solve(formula)

    if result is None:
        print("UNSAT")
    else:
        print("SAT")
        print("assignment:", result)


main()
