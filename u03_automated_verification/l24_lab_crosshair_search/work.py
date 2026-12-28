from contract import meets


def last_idx(xs: list[int], t: int) -> int | None:
    """
    post: __return__ is None or xs[__return__] == t
    """
    found = None
    for i in range(len(xs)):
        if xs[i] == t:
            found = i
    return found


def test_first(search):
    assert search([4, 2, 5], 4) == 0


TOOL = "0.0.0"
LOG = [
    # ("file.function", limit, "result"),
]
