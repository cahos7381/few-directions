/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankDrift

public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Basic

/-!
# Stationary truncation of an ordered family of clock gaps

Gap e separates the two clock labels e and e+1. We cut at e if e is
maximal on a contiguous stretch of at least H+1 gaps containing e.
A root block of labels is [-a,b), with b positive.
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank

structure Scale where
  le : ℤ → ℤ → Prop
  trans : ∀ {x y z}, le x y → le y z → le x z
  total : ∀ x y, le x y ∨ le y x

namespace Scale

variable {s : Scale} {H a b : ℕ} {e h l r : ℤ}

theorem refl (s : Scale) (h : ℤ) : s.le h h := (s.total h h).elim id id

def Pass (s : Scale) (h l r : ℤ) : Prop := ∀ k, l ≤ k → k < r → s.le k h

def Linked (s : Scale) (h x y : ℤ) : Prop := s.Pass h x y ∧ s.Pass h y x

def Cut (s : Scale) (H : ℕ) (e : ℤ) : Prop :=
  ∃ p q : ℤ, p ≤ e ∧ e < q ∧ p+H < q ∧ s.Pass e p q

def NoRays (s : Scale) : Prop :=
  ∀ h, ∃ l r, l < h ∧ h < r ∧ ¬ s.le l h ∧ ¬ s.le r h

structure Block (s : Scale) (H a b : ℕ) : Prop where
  pos : 0 < b
  left : s.Cut H (-(a:ℤ)-1)
  right : s.Cut H ((b:ℤ)-1)
  inside : ∀ e : ℤ, -(a:ℤ) ≤ e → e < (b:ℤ)-1 → ¬s.Cut H e

theorem maximal (s : Scale) (S : Finset ℤ) (hn : S.Nonempty) :
    ∃ h ∈ S, ∀ e ∈ S, s.le e h := by
  induction S using Finset.induction_on with
  | empty => exact (not_nonempty_empty hn).elim
  | @insert x S hx ih =>
    by_cases he : S.Nonempty
    · obtain ⟨h,hh,hm⟩ := ih he
      rcases s.total x h with hl|hl
      · refine ⟨h,mem_insert_of_mem hh,?_⟩
        intro e he
        rcases mem_insert.mp he with rfl|he
        · exact hl
        exact hm _ he
      refine ⟨x,mem_insert_self ..,?_⟩
      intro e he
      rcases mem_insert.mp he with rfl|he
      · exact s.refl _
      exact s.trans (hm _ he) hl
    rw [not_nonempty_iff_eq_empty.mp he]
    exact ⟨x,by simp,by simp [s.refl]⟩

theorem pass_max (s : Scale) (l r : ℤ) (hne : l < r) :
    ∃ h : ℤ, l ≤ h ∧ h < r ∧ s.Pass h l r := by
  obtain ⟨h,hh,hm⟩ := s.maximal (Ico l r) ⟨l,mem_Ico.mpr ⟨le_rfl,hne⟩⟩
  exact ⟨h,(mem_Ico.mp hh).1,(mem_Ico.mp hh).2,fun k hl hr => hm _ (mem_Ico.mpr ⟨hl,hr⟩)⟩

theorem cut_exists (s : Scale) (l : ℤ) (H : ℕ) :
    ∃ e : ℤ, l ≤ e ∧ e ≤ l+H ∧ s.Cut H e := by
  obtain ⟨e,he,hf,hp⟩ := s.pass_max l (l+H+1) (by omega)
  exact ⟨e,he,by omega,l,l+H+1,he,hf,by omega,hp⟩

theorem block_exists (s : Scale) (H : ℕ) : ∃ a b, s.Block H a b := by
  have hl : ∃ n : ℕ, s.Cut H (-(n:ℤ)-1) := by
    obtain ⟨e,_,he,hc⟩ := s.cut_exists (-(H:ℤ)-1) H
    exact ⟨(-e-1).toNat,by rwa [show -(((-e-1).toNat:ℕ):ℤ)-1=e by omega]⟩
  have hr : ∃ n : ℕ, s.Cut H (n:ℤ) := by
    obtain ⟨e,he,_,hc⟩ := s.cut_exists 0 H
    exact ⟨e.toNat,by rwa [Int.toNat_of_nonneg he]⟩
  let a := Nat.find hl
  let b := Nat.find hr
  refine ⟨a,b+1,?_,?_,?_,?_⟩
  · omega
  · exact Nat.find_spec hl
  · rw [show ((b+1:ℕ):ℤ)-1=(b:ℤ) by omega]
    exact Nat.find_spec hr
  intro e he he' hc
  rcases lt_or_ge e 0 with hn|hn
  · have ht : a ≤ (-e-1).toNat := Nat.find_min' hl
      (by rwa [show -(((-e-1).toNat:ℕ):ℤ)-1=e by omega])
    omega
  have ht : b ≤ e.toNat := Nat.find_min' hr (by rwa [Int.toNat_of_nonneg hn])
  omega

def left (s : Scale) (H : ℕ) : ℕ := (s.block_exists H).choose

def right (s : Scale) (H : ℕ) : ℕ := (s.block_exists H).choose_spec.choose

theorem root (s : Scale) (H : ℕ) : s.Block H (s.left H) (s.right H) :=
  (s.block_exists H).choose_spec.choose_spec

theorem Block.unique {c d : ℕ} (h : s.Block H a b) (h' : s.Block H c d) :
    a = c ∧ b = d := by
  have hb := h.pos
  have hd := h'.pos
  have h₁ : c ≤ a := by
    by_contra! he
    exact h'.inside _ (by omega) (by omega) h.left
  have h₂ : a ≤ c := by
    by_contra! he
    exact h.inside _ (by omega) (by omega) h'.left
  have h₃ : d ≤ b := by
    by_contra! he
    exact h'.inside _ (by omega) (by omega) h.right
  have h₄ : b ≤ d := by
    by_contra! he
    exact h.inside _ (by omega) (by omega) h'.right
  exact ⟨by omega,by omega⟩

theorem Block.short (h : s.Block H a b) : a+b ≤ H+1 := by
  obtain ⟨e,he,hf,hc⟩ := s.cut_exists (-(a:ℤ)) H
  by_contra! he'
  exact h.inside e he (by omega) hc

theorem NoRays.uncut (h : s.NoRays) (e : ℤ) : ∀ᶠ H in atTop, ¬s.Cut H e := by
  obtain ⟨l,r,hl,hr,h₁,h₂⟩ := h e
  filter_upwards [eventually_ge_atTop (r-l).toNat] with H hH
  rintro ⟨p,q,hp,hq,hn,hpass⟩
  have ha : l < p := by_contra fun hn => h₁ (hpass l (by omega) (by omega))
  have hb : q ≤ r := by_contra fun hn => h₂ (hpass r (by omega) (by omega))
  omega

theorem NoRays.growth (h : s.NoRays) :
    Tendsto s.left atTop atTop ∧ Tendsto s.right atTop atTop := by
  have ht (n : ℕ) : ∀ᶠ H in atTop, n ≤ s.left H ∧ n ≤ s.right H := by
    filter_upwards [(eventually_all_finset (Icc (-(n:ℤ)) n)).mpr
      (fun e _ => h.uncut e)] with H hh
    have hg := s.root H
    have hb := hg.pos
    constructor
    · by_contra! he
      exact hh _ (mem_Icc.mpr ⟨by omega,by omega⟩) hg.left
    by_contra! he
    exact hh _ (mem_Icc.mpr ⟨by omega,by omega⟩) hg.right
  exact ⟨tendsto_atTop.mpr fun n => (ht n).mono fun _ hh => hh.1,
    tendsto_atTop.mpr fun n => (ht n).mono fun _ hh => hh.2⟩

end Scale
end Directions.BandGap.Lift.Rank
