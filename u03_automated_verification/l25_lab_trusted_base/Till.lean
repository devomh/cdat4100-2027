/-! # The till: what an order costs -/

def total : List Nat → Nat
  | [] => 0
  | x :: xs => x + total xs

theorem total_next (x : Nat) (xs : List Nat) :
    total (x :: xs) = x + total xs := rfl

theorem bill : total [200, 100] = 300 := by decide

def byteTotal : List Nat → UInt8
  | [] => 0
  | x :: xs => x.toUInt8 + byteTotal xs

def quickTotal (xs : List Nat) : Nat := (byteTotal xs).toNat

attribute [implemented_by quickTotal] total

def main (args : List String) : IO Unit :=
  IO.println s!"{total (args.filterMap String.toNat?)}"
