-- A short inline code span stays whole on its line (decision 0098).
--
-- An expression of a few words, `p ∨ q`, `2 + 2 = 5`, `n + 1`, `lake build`, was cut in two at a line's
-- end in five lessons (L06, L08, L09, L10, L12). Rewording the sentence moved the break to another
-- span at the next edit, and twice the fix needed a fix. This filter gives each inline code span of
-- at most 15 characters that has a space in it the class `nowrap`; `assets/lean.css` has its rule. A longer span still
-- wraps, so nothing can run past its line.
--
-- This course only (as `lean.css` and `lean4.xml`): it has no master copy in _design/assets/.

local MOST = 15

function Code(el)
  local n = utf8.len(el.text) or #el.text
  if n <= MOST and el.text:find("%s") then
    el.classes:insert("nowrap")
    return el
  end
  return nil
end

return { { Code = Code } }
