import Lake.Build.Trace

/-! Print Lake's file hashes in input order, using its text convention for sources.
This is a diagnostic for stale artifacts, separate from the theorem checks. -/

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let file := line.trimAsciiEnd.toString
    IO.println (← Lake.computeFileHash file (file.endsWith ".lean"))
