grid = [
    [0, 0, 0, 0, 0],
    [4, 0, 0, 0, 2],
    [0, 0, 4, 0, 0],
    [0, 0, 0, 0, 4],
    [0, 0, 0, 0, 0],
]

horizontal_inequalities = [
    ['>', '',  '>', '>'],
    ['',  '',  '',  ''],
    ['',  '',  '',  ''],
    ['',  '',  '',  '<'],
    ['<', '<', '',  ''],
]

N = 5

def row_ok(item, row):
    return item not in grid[row]

def col_ok(item, col):
    return all(grid[r][col] != item for r in range(N))

def ineq_ok(item, row, col):
    if col > 0 and grid[row][col - 1] != 0:
        sign = horizontal_inequalities[row][col - 1]
        left = grid[row][col - 1]
        if sign == '>' and not left > item: return False
        if sign == '<' and not left < item: return False
    if col < N - 1 and grid[row][col + 1] != 0:
        sign = horizontal_inequalities[row][col]
        right = grid[row][col + 1]
        if sign == '<' and not item < right: return False
        if sign == '>' and not item > right: return False
    return True

def is_valid(item, row, col):
    return row_ok(item, row) and col_ok(item, col) and ineq_ok(item, row, col)

def find_empty():
    for r in range(N):
        for c in range(N):
            if grid[r][c] == 0:
                return r, c
    return None

def solve():
    spot = find_empty()
    if spot is None:
        return True              # no empty cells left: solved
    row, col = spot
    for val in range(1, N + 1):
        if is_valid(val, row, col):
            grid[row][col] = val
            if solve():
                return True
            grid[row][col] = 0   # backtrack
    return False

def main():
    if solve():
        for row in grid:
            print(row)
    else:
        print("No solution")

main()