include "Contract.dfy"

module Work refines Contract {
  ghost predicate CanSell(s: seq<nat>, i: int, n: nat) {
    false
  }

  ghost predicate Sold(s: seq<nat>, i: int, n: nat, after: seq<nat>) {
    true
  }

  method Sell(s: seq<nat>, i: int, n: nat) returns (after: seq<nat>) {
    return [];
  }

  lemma GoodSales() {}
  lemma BadSales() {}
  lemma ASale() {}
  lemma OneShelf(s: seq<nat>, i: int, n: nat, a: seq<nat>, b: seq<nat>) {}
}
