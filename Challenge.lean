module

public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Data.Multiset.Filter

/-!
# Recovering binary trees from path sums

A tip can store a whole recovered subtree. The operation joins two stored
values and the toll is the weight paid at the resulting internal vertex.
The observation at a tip is the sum of tolls on its strict ancestors.
-/

@[expose] public section

namespace ElasticFrontier
open Multiset

inductive Tree (A : Type) where
  | tip : A → Tree A
  | fork : Tree A → Tree A → Tree A

open Tree
variable {A : Type} (op : A → A → A) (w : A → ℕ)

/-- Full value. Taking op to be unordered grafting retains the topology. -/
def fold : Tree A → A
  | tip x => x
  | fork a b => op (fold a) (fold b)

/-- Records visible at the tips, with incoming prefix s. -/
def view : Tree A → ℕ → Multiset (A × ℕ)
  | tip x, s => {(x,s)}
  | fork a b, s =>
    let k := s + w (fold op (fork a b))
    view a k + view b k

/-- Cumulative path sums at internal vertices, with multiplicity. -/
def keys : Tree A → ℕ → Multiset ℕ
  | tip _, _ => 0
  | fork a b, s =>
    let k := s + w (fold op (fork a b))
    k ::ₘ (keys a k + keys b k)

/-- A checkable trace. Merge exactly two top entries, subtract their
parent toll, and continue until the one remaining entry has prefix zero. -/
inductive Trace : Multiset (A × ℕ) → A → Prop where
  | last (x : A) : Trace {(x,0)} x
  | merge (a b : A) (m : ℕ) (r : Multiset (A × ℕ)) (y : A)
      (lt : ∀ p ∈ r, p.2 < m) (pay : w (op a b) ≤ m)
      (tail : Trace ((op a b, m - w (op a b)) ::ₘ r) y) :
      Trace ((a,m) ::ₘ (b,m) ::ₘ r) y

/-- At a positive maximum the number of records is twice the number
of internal vertices attaining that path sum. This includes ties. -/
theorem top_count (hw : ∀ x, 0 < w x) (t : Tree A) (m : ℕ) (hm : 0 < m)
    (h : ∀ p ∈ view op w t 0, p.2 ≤ m) :
    ((view op w t 0).filter (fun p => p.2 = m)).card =
      2 * ((keys op w t 0).filter (fun k => k = m)).card := by
  sorry

/-- A separated tree admits a complete decoding trace. -/
theorem complete (hw : ∀ x, 0 < w x) (t : Tree A)
    (sep : (keys op w t 0).Nodup) :
    Trace op w (view op w t 0) (fold op t) := by
  sorry

/-- A successful trace certifies both the value and separation for every
competing tree. Together with completeness this gives an equivalence. -/
theorem sound (hw : ∀ x, 0 < w x) (hc : ∀ x y, op x y = op y x)
    (t : Tree A) (y : A) (run : Trace op w (view op w t 0) y) :
    fold op t = y ∧ (keys op w t 0).Nodup := by
  sorry

end ElasticFrontier
