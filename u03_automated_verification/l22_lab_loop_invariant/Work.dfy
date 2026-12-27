include "Contract.dfy"

module Work refines Contract {
  method FirstIdx(t: nat, s: seq<nat>) returns (r: int) {
    var i := 0;
    while i < |s|
      invariant 0 <= i <= |s|
    {
      if s[i] == t { return i; }
      i := i + 1;
    }
    return -1;
  }

  method LastIdx(t: nat, s: seq<nat>) returns (r: int) {
    return -1;
  }
}
