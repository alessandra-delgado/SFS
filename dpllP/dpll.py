def setLiteral(formula, literal):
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
    return any(len(c) == 0 for c in formula)

def solve(formula, assignment=None):
    assignment = {} if assignment is None else assignment.copy()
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
    literal = next(iter(formula[0]))
    for choice in (literal, -literal):
        newAssignment = assignment.copy()
        newAssignment[abs(choice)] = choice > 0
        result = solve(setLiteral(formula, choice), newAssignment)
        if result is not None:
            return result
    return None