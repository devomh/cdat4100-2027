import Work

def main (args : List String) : IO Unit :=
  match args.filterMap String.toNat? with
  | t :: xs =>
    match firstIdx t xs with
    | some i => IO.println s!"position {i}"
    | none => IO.println "absent"
  | [] => IO.println "search <target> <number> <number> ..."
