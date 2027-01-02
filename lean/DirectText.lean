/-!
# The text of direct/index.js

It's in the programs, so that they can put its parts into a page (`ReactCompiler/Direct/Link.lean`). Lake makes this module again when the file has changed, which is why it's a library of its own.
-/

def ReactCompiler.Direct.runtimeText : String := include_str "../direct/index.js"
