abstract module Contract {
  // Can n units of product i be sold from the shelf s?
  ghost predicate CanSell(s: seq<nat>, i: int, n: nat)

  // Is `after` what the shelf must be after that sale?
  ghost predicate Sold(s: seq<nat>, i: int, n: nat, after: seq<nat>)
    requires CanSell(s, i, n)

  method Sell(s: seq<nat>, i: int, n: nat) returns (after: seq<nat>)
    requires CanSell(s, i, n)
    ensures Sold(s, i, n, after)

  lemma GoodSales()
    ensures CanSell([5, 0, 8], 0, 5)
    ensures CanSell([5, 0, 8], 1, 0)
    ensures CanSell([5, 0, 8], 2, 3)

  lemma BadSales()
    ensures !CanSell([5, 0, 8], 0, 6)
    ensures !CanSell([5, 0, 8], 3, 1)
    ensures !CanSell([5, 0, 8], -1, 1)

  lemma ASale()
    requires CanSell([5, 0, 8], 0, 2)
    ensures Sold([5, 0, 8], 0, 2, [3, 0, 8])

  lemma OneShelf(s: seq<nat>, i: int, n: nat, a: seq<nat>, b: seq<nat>)
    requires CanSell(s, i, n) && Sold(s, i, n, a) && Sold(s, i, n, b)
    ensures a == b
}
