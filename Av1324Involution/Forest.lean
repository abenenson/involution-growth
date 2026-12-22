module
public import Mathlib.Data.List.Basic

/-! # Forest traversals, encoding and inversion

A node holds a child forest and its remaining siblings. The second traversal
reverses all sibling lists, including the list of roots.
-/
@[expose] public section
namespace Av1324Involution

inductive Forest
  | nil
  | node (child rest : Forest)
  deriving DecidableEq

namespace Forest

def join : Forest → Forest → Forest
  | nil, g => g
  | node c r, g => node c (r.join g)

/-- Reverse each sibling list. -/
def mirror : Forest → Forest
  | nil => nil
  | node c r => r.mirror.join (node c.mirror nil)

/-- Contour with true for a vertex entrance. -/
def path : Forest → List Bool
  | nil => []
  | node c r => true :: (c.path ++ false :: r.path)

/-- Parser for an arbitrary continuation of completed forests.
A close starts a child list. An open returns that list to its parent. -/
def parseStep : Bool → List Forest → List Forest
  | false, s => nil :: s
  | true, c :: r :: s => node c r :: s
  | true, _ => []

def parse (w : List Bool) := (w.foldr parseStep [nil]).headD nil

end Forest


namespace Forest

@[simp] theorem join_nil (f : Forest) : f.join nil = f := by
  induction f <;> simp_all [join]

theorem join_assoc (a b c : Forest) : (a.join b).join c = a.join (b.join c) := by
  induction a <;> simp_all [join]

@[simp] theorem mirror_join (f g : Forest) : (f.join g).mirror = g.mirror.join f.mirror := by
  induction f <;> simp_all [join, mirror, join_assoc]

@[simp] theorem mirror_mirror (f : Forest) : f.mirror.mirror = f := by
  induction f <;> simp_all [mirror,join]

@[simp] theorem path_join (f g : Forest) : (f.join g).path = f.path ++ g.path := by
  induction f <;> simp_all [path,join]

/-- Mirror reverses the contour and interchanges opens and closes. -/
theorem path_mirror (f : Forest) : f.mirror.path = f.path.reverse.map (!·) := by
  induction f <;> simp_all [path,mirror]

theorem fold_path (f : Forest) (s : List Forest) :
    f.path.foldr parseStep (nil :: s) = f :: s := by
  induction f generalizing s with
  | nil => rfl
  | node c r ih ir =>
    simp only [path, List.foldr_cons, List.foldr_append, ir]
    rw [show parseStep false (r :: s) = nil :: r :: s from rfl, ih]
    rfl

@[simp] theorem parse_path (f : Forest) : parse f.path = f := by
  simp [parse, fold_path]

end Forest
end Av1324Involution
