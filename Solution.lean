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

private theorem forceBound (t : Tree A) (s m : ℕ)
    (h : ∀ p ∈ view op w t s, p.2 ≤ m) :
    s ≤ m ∧ ∀ k ∈ keys op w t s, k ≤ m := by
  induction t generalizing s with
  | tip x => exact ⟨h (x,s) (by simp [view]),by simp [keys]⟩
  | fork a b ha hb =>
    simp only [view, mem_add, or_imp, forall_and] at h
    obtain ⟨u,v⟩ := ha _ h.1
    obtain ⟨_,z⟩ := hb _ h.2
    exact ⟨(Nat.le_add_right ..).trans u, by simpa only [keys, mem_cons, mem_add,
        or_imp, forall_and, forall_eq] using And.intro u (And.intro v z)⟩

private theorem location (t : Tree A) (s : ℕ) (p : A × ℕ)
    (h : p ∈ view op w t s) : p.2 = s ∨ p.2 ∈ keys op w t s := by
  induction t generalizing s with
  | tip x => simp [view] at h; simp [h]
  | fork a b ha hb =>
    right
    simp only [view, mem_add] at h
    simp only [keys, mem_cons, mem_add]
    rcases h with h|h
    · exact (ha _ h).imp_right Or.inl
    · exact (hb _ h).imp_right Or.inr

private theorem strict (hw : ∀ x, 0 < w x) (t : Tree A) (s k : ℕ)
    (hk : k ∈ keys op w t s) : s < k := by
  induction t generalizing s with
  | tip => simp [keys] at hk
  | fork a b ha hb =>
    have e := Nat.lt_add_of_pos_right (n := s) (hw (fold op (fork a b)))
    simp only [keys, mem_cons, mem_add] at hk
    rcases hk with rfl|h|h
    · exact e
    · exact e.trans (ha _ h)
    · exact e.trans (hb _ h)

private theorem pop (hw : ∀ x, 0 < w x) (t : Tree A) (s m : ℕ)
    (hm : m ∈ keys op w t s) (h : ∀ k ∈ keys op w t s, k ≤ m) :
    ∃ (x y : A) (r : Multiset (A × ℕ)) (u : Tree A),
      view op w t s = (x,m) ::ₘ (y,m) ::ₘ r ∧
      view op w u s = (op x y,m - w (op x y)) ::ₘ r ∧
      fold op u = fold op t ∧ keys op w t s = m ::ₘ keys op w u s ∧
      w (op x y) ≤ m := by
  induction t generalizing s with
  | tip => simp [keys] at hm
  | fork a b ha hb =>
    let k := s + w (fold op (fork a b))
    change m ∈ k ::ₘ (keys op w a k + keys op w b k) at hm
    change ∀ z ∈ k ::ₘ (keys op w a k + keys op w b k), z ≤ m at h
    have la : ∀ z ∈ keys op w a k, z ≤ m :=
      fun z hz => h z (mem_cons_of_mem (mem_add.mpr (Or.inl hz)))
    have lb : ∀ z ∈ keys op w b k, z ≤ m :=
      fun z hz => h z (mem_cons_of_mem (mem_add.mpr (Or.inr hz)))
    simp only [mem_cons, mem_add] at hm
    rcases hm with he|hm|hm
    · have atip : ∀ v : Tree A, (∀ z ∈ keys op w v k, z ≤ m) → ∃ x, v = tip x := by
        rintro (x|⟨c,d⟩) hx
        · exact ⟨x,rfl⟩
        · have e := hx (k + w (fold op (fork c d))) (by simp [keys])
          have := hw (fold op (fork c d))
          omega
      obtain ⟨x,rfl⟩ := atip a la
      obtain ⟨y,rfl⟩ := atip b lb
      change m = s + w (op x y) at he
      refine ⟨x,y,0,tip (op x y),?_,?_,rfl,?_,by omega⟩ <;>
        simp [view, keys, fold, he, singleton_add]
    · obtain ⟨x,y,r,u,e,f,g,i,j⟩ := ha k hm la
      refine ⟨x,y,r + view op w b k,fork u b,?_,?_,by simp [fold,g],?_,j⟩
      · change view op w a k + view op w b k = _
        rw [e,cons_add,cons_add]
      · simp only [view,fold,g]; change view op w u k + view op w b k = _
        rw [f,cons_add]
      · simp only [keys,fold,g]
        change k ::ₘ (keys op w a k + keys op w b k) = _
        rw [i,cons_add,cons_swap]; rfl
    · obtain ⟨x,y,r,u,e,f,g,i,j⟩ := hb k hm lb
      refine ⟨x,y,view op w a k + r,fork a u,?_,?_,by simp [fold,g],?_,j⟩
      · change view op w a k + view op w b k = _
        rw [e,add_cons,add_cons]
      · simp only [view,fold,g]; change view op w a k + view op w u k = _
        rw [f,add_cons]
      · simp only [keys,fold,g]
        change k ::ₘ (keys op w a k + keys op w b k) = _
        rw [i,add_cons,cons_swap]; rfl

private theorem peak (l : Multiset ℕ) (h : l ≠ 0) :
    ∃ m ∈ l, ∀ k ∈ l, k ≤ m := by
  induction l using Multiset.induction_on with
  | empty => contradiction
  | cons a l ih =>
    by_cases z : l = 0
    · exact ⟨a,by simp,by simp [z]⟩
    obtain ⟨m,hm,e⟩ := ih z
    by_cases v : a ≤ m
    · exact ⟨m,by simp [hm],by simpa [or_imp,forall_and] using And.intro v e⟩
    · exact ⟨a,by simp,by
        intro x hx
        rcases mem_cons.mp hx with rfl|h'
        · exact le_rfl
        · exact (e x h').trans (le_of_not_ge v)⟩

private theorem num (hw : ∀ x, 0 < w x) (m : ℕ) (hm : 0 < m) (n : ℕ)
    (t : Tree A) (hn : (keys op w t 0).card ≤ n)
    (h : ∀ p ∈ view op w t 0, p.2 ≤ m) :
    ((view op w t 0).filter (fun p => p.2 = m)).card =
      2 * ((keys op w t 0).filter (fun k => k = m)).card := by
  induction n using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    by_cases z : m ∈ keys op w t 0
    · obtain ⟨a,b,r,u,e,f,_,g,_⟩ := pop op w hw t 0 m z (forceBound op w t 0 m h).2
      rw [g,card_cons] at hn
      have e' := ih (keys op w u 0).card (by omega) u le_rfl (by
        rw [f]
        intro p hp
        rcases mem_cons.mp hp with rfl|h'
        · exact Nat.sub_le .. 
        · exact h p (by rw [e]; simp [h']))
      have less : m - w (op a b) < m := Nat.sub_lt hm (hw _)
      rw [f,filter_cons_of_neg (p := fun p : A × ℕ => p.2 = m) _ (show ¬(op a b, m - w (op a b)).2 = m from less.ne)] at e'
      rw [e, g, filter_cons_of_pos (p := fun p : A × ℕ => p.2 = m) _ rfl, filter_cons_of_pos (p := fun p : A × ℕ => p.2 = m) _ rfl,filter_cons_of_pos (p := fun k : ℕ => k = m) _ rfl,
        card_cons,card_cons,card_cons]
      omega
    · have emp : (view op w t 0).filter (fun p => p.2 = m) = 0 := by
        apply filter_eq_nil.mpr
        intro p hp he
        rcases location op w t 0 p hp with l|l
        · exact hm.ne (l.symm.trans he)
        · exact z (he ▸ l)
      have ek : (keys op w t 0).filter (fun k => k = m) = 0 := by
        apply filter_eq_nil.mpr
        rintro k hk rfl
        exact z hk
      simp [emp,ek]

private theorem generate (hw : ∀ x, 0 < w x) (n : ℕ) (t : Tree A)
    (hn : (keys op w t 0).card ≤ n) (sep : (keys op w t 0).Nodup) :
    Trace op w (view op w t 0) (fold op t) := by
  induction n using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    by_cases z : keys op w t 0 = 0
    · cases t with
      | tip x => exact .last x
      | fork a b => simp [keys] at z
    obtain ⟨m,hm,h⟩ := peak _ z
    have hm' := strict op w hw t 0 m hm
    obtain ⟨a,b,r,u,e,f,g,j,pay⟩ := pop op w hw t 0 m hm h
    rw [j,card_cons] at hn
    rw [j,nodup_cons] at sep
    have tail := ih (keys op w u 0).card (by omega) u le_rfl sep.2
    rw [f,g] at tail
    rw [e]
    refine .merge a b m r _ ?_ pay tail
    intro p hp
    have lp : p ∈ view op w u 0 := by rw [f]; simp [hp]
    rcases location op w u 0 p lp with he|he
    · exact he ▸ hm'
    · exact lt_of_le_of_ne (h _ (by rw [j]; simp [he])) (by
        intro eq; exact sep.1 (eq ▸ he))

private theorem pairEq (hc : ∀ x y, op x y = op y x) (a b x y : A)
    (m : ℕ) (r s : Multiset (A × ℕ)) (lt : ∀ p ∈ r, p.2 < m)
    (h : (a,m) ::ₘ (b,m) ::ₘ r = (x,m) ::ₘ (y,m) ::ₘ s) :
    op a b = op x y ∧ r = s := by
  have ne (v : A) : (v,m) ∉ r := fun hv => (lt _ hv).false
  have aux (i j : A) (he : (i,m) ::ₘ r = (j,m) ::ₘ s) : i = j ∧ r = s := by
    rcases cons_eq_cons.mp he with ⟨u,v⟩|⟨_,t,u,_⟩
    · exact ⟨(Prod.mk.inj u).1,v⟩
    · exact False.elim (ne j (by rw [u]; simp))
  have hx : (x,m) ∈ (a,m) ::ₘ (b,m) ::ₘ r := by rw [h]; simp
  simp only [mem_cons, Prod.mk.injEq, and_true, ne, or_false] at hx
  rcases hx with rfl|rfl
  · obtain ⟨rfl,rfl⟩ := aux _ _ ((cons_inj_right _).mp h)
    exact ⟨rfl,rfl⟩
  · rw [cons_swap] at h
    obtain ⟨rfl,rfl⟩ := aux _ _ ((cons_inj_right _).mp h)
    exact ⟨hc _ _,rfl⟩

private theorem certify (hw : ∀ x, 0 < w x) (hc : ∀ x y, op x y = op y x)
    {v : Multiset (A × ℕ)} {y : A} (run : Trace op w v y) (t : Tree A)
    (eq : view op w t 0 = v) : fold op t = y ∧ (keys op w t 0).Nodup := by
  induction run generalizing t with
  | last y =>
    cases t with
    | tip x => simpa [view,fold,keys] using eq
    | fork a b =>
      have bound := (forceBound op w (fork a b) 0 0 (by simp [eq])).2
      have z := bound (0 + w (fold op (fork a b))) (by simp [keys])
      have := hw (fold op (fork a b)); omega
  | merge a b m r y lt pay _ ih =>
    have hm : 0 < m := (hw _).trans_le pay
    have h : ∀ p ∈ view op w t 0, p.2 ≤ m := by
      rw [eq]
      intro p hp
      simp only [mem_cons] at hp
      rcases hp with rfl|rfl|hh
      · exact le_rfl
      · exact le_rfl
      · exact (lt p hh).le
    have hm' : m ∈ keys op w t 0 := (location op w t 0 (a,m)
      (by rw [eq];simp)).resolve_left hm.ne'
    obtain ⟨x,z,s,u,e,f,g,j,_⟩ := pop op w hw t 0 m hm' (forceBound op w t 0 m h).2
    obtain ⟨l,rfl⟩ := pairEq op hc a b x z m r s lt (eq.symm.trans e)
    rw [← l] at f
    obtain ⟨v,sep⟩ := ih u f
    have bd : ∀ p ∈ view op w u 0, p.2 ≤ m-1 := by
      rw [f]
      intro p hp
      rcases mem_cons.mp hp with rfl|h'
      · exact Nat.le_sub_one_of_lt (Nat.sub_lt hm (hw _))
      · exact Nat.le_sub_one_of_lt (lt _ h')
    rw [← g, j, nodup_cons]
    refine ⟨v,?_,sep⟩
    intro he
    have := (forceBound op w u 0 (m-1) bd).2 m he
    omega

/-- At a positive maximum the number of records is twice the number
of internal vertices attaining that path sum. This includes ties. -/
theorem top_count (hw : ∀ x, 0 < w x) (t : Tree A) (m : ℕ) (hm : 0 < m)
    (h : ∀ p ∈ view op w t 0, p.2 ≤ m) :
    ((view op w t 0).filter (fun p => p.2 = m)).card =
      2 * ((keys op w t 0).filter (fun k => k = m)).card := by
  exact num op w hw m hm _ t le_rfl h

/-- A separated tree admits a complete decoding trace. -/
theorem complete (hw : ∀ x, 0 < w x) (t : Tree A)
    (sep : (keys op w t 0).Nodup) :
    Trace op w (view op w t 0) (fold op t) := by
  exact generate op w hw _ t le_rfl sep

/-- A successful trace certifies both the value and separation for every
competing tree. Together with completeness this gives an equivalence. -/
theorem sound (hw : ∀ x, 0 < w x) (hc : ∀ x y, op x y = op y x)
    (t : Tree A) (y : A) (run : Trace op w (view op w t 0) y) :
    fold op t = y ∧ (keys op w t 0).Nodup := by
  exact certify op w hw hc run t rfl

end ElasticFrontier
