abstract module Contract {
  // The first position of the list s that holds t, or -1.
  method FirstIdx(t: nat, s: seq<nat>) returns (r: int)
    ensures -1 <= r < |s|
    ensures r >= 0 ==> s[r] == t
    ensures r >= 0 ==> forall j :: 0 <= j < r ==> s[j] != t
    ensures r == -1 ==> forall j :: 0 <= j < |s| ==> s[j] != t

  // The last position of the list s that holds t, or -1.
  method LastIdx(t: nat, s: seq<nat>) returns (r: int)
    ensures -1 <= r < |s|
    ensures r >= 0 ==> s[r] == t
    ensures r >= 0 ==> forall j :: r < j < |s| ==> s[j] != t
    ensures r == -1 ==> forall j :: 0 <= j < |s| ==> s[j] != t
}
