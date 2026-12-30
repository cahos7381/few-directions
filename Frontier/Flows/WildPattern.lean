/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildFollowers
public import Mathlib.Tactic.Choose

/-!
# A local five-crossing pattern forced by repeated speeds
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
variable {Ω : Type*}

namespace Flow

variable (P : Flow Ω)

def Near (ω : Ω) (L : ℕ) (t i k : ℤ) : Prop :=
  ∃ j ∈ Tail.axis L, P.Swap ω (t+j) i k

def Pattern (ω : Ω) (L : ℕ) (t x u y z : ℤ) : Prop :=
  P.Follows ω x u ∧ P.Swap ω t x y ∧ P.Near ω L t x z ∧
    P.Near ω L t y z ∧ P.Near ω L t u z ∧ P.Near ω L t u y

/-- We need enough possible fourth vertices to avoid two lines in a finite drawing. -/
def Many (ω : Ω) (B L : ℕ) (t x u y : ℤ) : Prop :=
  ∃ Z : Finset ℤ, 2*B < Z.card ∧ ∀ z ∈ Z, P.Pattern ω L t x u y z

def Cell (ω : Ω) (B L : ℕ) (t a : ℤ) : Prop :=
  ∃ x u y, P.rank ω t x = a ∧ P.Many ω B L t x u y

def Witness (ω : Ω) (B L : ℕ) : Prop := ∃ u y, P.Many ω B L 0 0 u y

def ThreePast (ω : Ω) (a : ℤ) : Prop :=
  ∃ i k l, a ≤ i ∧ a ≤ k ∧ a ≤ l ∧ P.speed ω i ≠ P.speed ω k ∧
    P.speed ω i ≠ P.speed ω l ∧ P.speed ω k ≠ P.speed ω l

def Three (ω : Ω) : Prop :=
  ∃ i k l, P.speed ω i ≠ P.speed ω k ∧ P.speed ω i ≠ P.speed ω l ∧ P.speed ω k ≠ P.speed ω l

variable {P} {ω : Ω} {B L : ℕ} {t x u y z : ℤ}

theorem Near.ne (h : P.Near ω L t x y) : x ≠ y := by
  obtain ⟨_,_,he⟩ := h
  exact he.ne

theorem near_iff (P : Flow Ω) (ω : Ω) (L : ℕ) (t x y : ℤ) :
    P.Near ω L t x y ↔ ∃ j, -(L:ℤ) ≤ j - t ∧ j - t ≤ L ∧ P.Swap ω j x y := by
  constructor
  · rintro ⟨j,hj,hs⟩
    exact ⟨t+j, by simpa only [add_sub_cancel_left] using (mem_Icc.mp hj).1,
      by simpa only [add_sub_cancel_left] using (mem_Icc.mp hj).2, hs⟩
  · rintro ⟨j,h₁,h₂,hs⟩
    exact ⟨j-t, mem_Icc.mpr ⟨h₁,h₂⟩, by rwa [add_sub_cancel]⟩

theorem Separated.pattern (h : P.Separated ω) (L : ℕ) (t a x u y z : ℤ) :
    P.Pattern (P.root ω t a) L 0 (P.renumber ω t a x) (P.renumber ω t a u)
      (P.renumber ω t a y) (P.renumber ω t a z) ↔ P.Pattern ω L t x u y z := by
  rw [Pattern, h.follows, Pattern]
  simp only [Near, renumber, P.swap_root, zero_add, add_zero]

theorem Many.one (h : P.Many ω B L t x u y) : ∃ z, P.Pattern ω L t x u y z := by
  obtain ⟨Z,hZ,hp⟩ := h
  obtain ⟨z,hz⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hZ)
  exact ⟨z,hp z hz⟩

theorem Separated.many (h : P.Separated ω) (B L : ℕ) (t a x u y : ℤ) :
    P.Many (P.root ω t a) B L 0 (P.renumber ω t a x) (P.renumber ω t a u)
      (P.renumber ω t a y) ↔ P.Many ω B L t x u y := by
  let e := Equiv.ofBijective _ (P.renumber_bij ω t a)
  constructor
  · rintro ⟨Z,hZ,hp⟩
    refine ⟨Z.image e.symm,by rwa [card_image_of_injective _ e.symm.injective],?_⟩
    intro z hz
    obtain ⟨z,hm,rfl⟩ := mem_image.mp hz
    apply (h.pattern L t a x u y _).mp
    rw [show P.renumber ω t a (e.symm z) = z from e.apply_symm_apply z]
    exact hp z hm
  rintro ⟨Z,hZ,hp⟩
  refine ⟨Z.image e,by rwa [card_image_of_injective _ e.injective],?_⟩
  intro z hz
  obtain ⟨z,hm,rfl⟩ := mem_image.mp hz
  exact (h.pattern L t a x u y z).mpr (hp z hm)

theorem Separated.witness (h : P.Separated ω) (B L : ℕ) (t a : ℤ) :
    P.Witness (P.root ω t a) B L ↔ P.Cell ω B L t a := by
  constructor
  · rintro ⟨u,y,he⟩
    obtain ⟨x,hx⟩ := (P.renumber_bij ω t a).2 0
    obtain ⟨u',rfl⟩ := (P.renumber_bij ω t a).2 u
    obtain ⟨y',rfl⟩ := (P.renumber_bij ω t a).2 y
    exact ⟨x,u',y',sub_eq_zero.mp hx,(h.many B L t a _ _ _).mp (by rw [hx]; exact he)⟩
  · rintro ⟨x,u,y,hx,he⟩
    have hx' : P.renumber ω t a x = 0 := sub_eq_zero.mpr hx
    have hp := (h.many B L t a x u y).mpr he
    rw [hx'] at hp
    exact ⟨_,_,hp⟩

theorem Three.other (h : P.Three ω) (x : ℤ) :
    ∃ y z, P.speed ω x ≠ P.speed ω y ∧ P.speed ω x ≠ P.speed ω z ∧ P.speed ω y ≠ P.speed ω z := by
  obtain ⟨i,k,l,hik,hil,hkl⟩ := h
  by_cases hi : P.speed ω x = P.speed ω i
  · exact ⟨k,l,hi ▸ hik,hi ▸ hil,hkl⟩
  by_cases hk : P.speed ω x = P.speed ω k
  · exact ⟨i,l,hi,hk ▸ hkl,hil⟩
  exact ⟨i,k,hi,hk,hik⟩

theorem ThreePast.other {a : ℤ} (h : P.ThreePast ω a) (x y : ℤ) :
    ∃ z, a ≤ z ∧ P.speed ω x ≠ P.speed ω z ∧ P.speed ω y ≠ P.speed ω z := by
  obtain ⟨i,k,l,hi,hk,hl,hik,hil,hkl⟩ := h
  by_contra! hn
  have he (z) (hz : a ≤ z) : P.speed ω x = P.speed ω z ∨ P.speed ω y = P.speed ω z :=
    or_iff_not_imp_left.mpr (hn z hz)
  rcases he i hi with h|h <;> rcases he k hk with h'|h' <;> rcases he l hl with h''|h''
    <;> first | exact hik (h.symm.trans h') | exact hil (h.symm.trans h'') |
      exact hkl (h'.symm.trans h'')

theorem many_others (h : ∀ a, P.ThreePast ω a) (x y : ℤ) (n : ℕ) :
    ∃ Z : Finset ℤ, Z.card = n ∧
      ∀ z ∈ Z, P.speed ω x ≠ P.speed ω z ∧ P.speed ω y ≠ P.speed ω z := by
  induction n with
  | zero => exact ⟨∅,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨Z,hc,he⟩ := ih
    obtain ⟨z,hz,hs⟩ := (h ((↑(Z.sup Int.natAbs) : ℤ)+1)).other x y
    have hn : z ∉ Z := by
      intro hm
      have hl := le_sup (f:=Int.natAbs) hm
      omega
    refine ⟨insert z Z,by rw [card_insert_of_notMem hn,hc],?_⟩
    intro w hw
    rcases mem_insert.mp hw with rfl|hw
    · exact hs
    exact he w hw

theorem Near.mono {M : ℕ} (h : P.Near ω L t x y) (hl : L ≤ M) : P.Near ω M t x y := by
  obtain ⟨j,hj,he⟩ := h
  refine ⟨j,mem_Icc.mpr ?_,he⟩
  have := mem_Icc.mp hj
  omega

theorem Pattern.mono {M : ℕ} (h : P.Pattern ω L t x u y z) (hl : L ≤ M) :
    P.Pattern ω M t x u y z := by
  obtain ⟨hf,hs,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨hf,hs,h₁.mono hl,h₂.mono hl,h₃.mono hl,h₄.mono hl⟩

theorem Three.cell (h : P.Three ω) (hd : P.Travelling ω) (htail : ∀ a, P.ThreePast ω a)
    (hn : ¬Injective (P.speed ω)) (B : ℕ) : ∃ L t a, P.Cell ω B L t a := by
  obtain ⟨x,u,hxu⟩ := follower_of_noninjective hn
  obtain ⟨y,_,hxy,_⟩ := h.other x
  have hs := exists_swap (F := P) (ω := ω) hd
  obtain ⟨t,ht⟩ := hs x y hxy
  obtain ⟨l,hl⟩ := hs u y (hxu.2.1 ▸ hxy)
  obtain ⟨Z,hZ,hother⟩ := many_others htail x y (2*B+1)
  have hex (z) (hz : z ∈ Z) : ∃ L, P.Pattern ω L t x u y z := by
    obtain ⟨hxz,hyz⟩ := hother z hz
    obtain ⟨i,hi⟩ := hs x z hxz
    obtain ⟨j,hj⟩ := hs y z hyz
    obtain ⟨k,hk⟩ := hs u z (hxu.2.1 ▸ hxz)
    let L := (i-t).natAbs + (j-t).natAbs + (k-t).natAbs + (l-t).natAbs
    refine ⟨L,hxu,ht,?_,?_,?_,?_⟩
    all_goals rw [P.near_iff]
    · exact ⟨i,by unfold L; omega,by unfold L; omega,hi⟩
    · exact ⟨j,by unfold L; omega,by unfold L; omega,hj⟩
    · exact ⟨k,by unfold L; omega,by unfold L; omega,hk⟩
    · exact ⟨l,by unfold L; omega,by unfold L; omega,hl⟩
  choose! f hf using hex
  exact ⟨Z.sup f,t,P.rank ω t x,x,u,y,rfl,Z,by omega,
    fun z hz => (hf z hz).mono (le_sup (f:=f) hz)⟩

end Flow

end Directions.BandGap.Lift.Rank.Wild
