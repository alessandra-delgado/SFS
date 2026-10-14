from lark import Lark, Tree, Token

def tokenize(items):
    print(f"Tokenized items: {items}")
    pass

def bitBlast(number):
    binary = bin(number)[2:]  # Convert to binary and remove the '0b' prefix
    binList = [int(bit) for bit in binary]
    print(f"Bit-blasted representation of {number}: {binList}")


def process(node):
    knownVars = {}
    exportString = ''
    if isinstance(node, Token):
        return node.value

    if isinstance(node, Tree):
        operation = str(node.data)

        children = [process(child) for child in node.children]

        print("Operation:", operation)
        print("Operands:", children)
        if operation != "variable" and operation != "start":
            for item in children:
                print(type(item))
                #if item is dict: descobrir como fazer comparacao de tipos
                if type(item) != type("a"): 
                    checkedVar = item.get("operands")[0]
                    if checkedVar in knownVars.keys():

                        print('a', item.get("operands"))
        return {
            "operation": operation,
            "operands": children
        }

with open("grammar.lark") as f:
    grammar = f.read()

parser = Lark(grammar, start="start")

text = "x[2] / y[2]"

tree = parser.parse(text)
print(tree)
subtrees = list(tree.iter_subtrees())
lastItem = subtrees[-1]

processed_tree = process(tree)

#parsing
#lexing
#flattening

#x + y = 10