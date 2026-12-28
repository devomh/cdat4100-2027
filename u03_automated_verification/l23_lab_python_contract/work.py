def meets(xs: list[int], t: int, r: int | None) -> bool:
    """Is r the position of the first t in xs, or None when t is absent?"""
    if not r:
        return t not in xs
    return xs[r] == t


def from_signed(r: int) -> int | None:
    """An answer in Dafny's form, -1 for absent, in Python's form."""
    return r
