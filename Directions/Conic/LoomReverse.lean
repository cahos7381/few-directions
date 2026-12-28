module

public import Directions.Conic.SectorConic

/-!
Transposed version of the rectangle gain. Along a column the crossings
are read in decreasing starting rank. Only the target team must be still.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.Wiring.Sectors
namespace Reverse

open Views.Spread Observers
variable {P A B : Finset ℂ} {i j r D : ℕ} {x y u v : ℂ}

theorem reverse_team (hp : Regular P) (hb : B ⊆ P) (i : ℕ) :
    ∃ f : ℕ → ℂ, (∀ k < B.card, f k ∈ B) ∧
      ∀ k l, k < l → l < B.card → place P i (f l) < place P i (f k) := by
  obtain ⟨g,hg,ho⟩ := enumerate_team hp hb i
  exact ⟨fun k => g (B.card-1-k),fun k hk => hg _ (by omega),
    fun _ _ hkl hl => ho _ _ (by omega) (by omega)⟩

theorem reverse_ray (hx : x ∈ P) (hy : y ∈ P) (hu : u ∈ P) (hv : v ∈ P)
    (hxy : y.re < x.re) (huv : v.re < u.re) (he : tick P x y = tick P u v) :
    ray (y-x) = ray (v-u) := by
  rw [ray_eq_iff (sub_ne_zero.mpr (ne_of_apply_ne _ hxy.ne))
    (sub_ne_zero.mpr (ne_of_apply_ne _ huv.ne)),code_sub_swap y x,code_sub_swap v u,
      ← slope_code hxy,← slope_code huv]
  rw [tick_symm P x y,tick_symm P u v] at he
  exact congrArg wrap (Grid.rank_inj _ (slope_mem hy hx hxy) (slope_mem hv hu huv) he)

def contact (P : Finset ℂ) (i j : ℕ) (x y : ℂ) :=
  y.re < x.re ∧ i ≤ tick P x y ∧ tick P x y < j

theorem contact_iff : contact P i j x y ↔ meeting P i j y x := by
  unfold contact meeting
  rw [tick_symm]

structure Sheet (P A : Finset ℂ) (i r D : ℕ) (f : ℕ → ℂ) : Prop where
  sub : A ⊆ P
  mem : ∀ k < 3*r, f k ∈ P
  meet : ∀ x ∈ A, ∀ k < 3*r, contact P i (i+D*r) x (f k)
  inc : ∀ x ∈ A, ∀ k l, k < l → l < 3*r → tick P x (f k) < tick P x (f l)

namespace Sheet
variable {f : ℕ → ℂ} (h : Sheet P A i r D f)
include h

theorem density :
    r*A.card ≤ 2*mass (range r) (retained P A D f) := by
  let R (a : ℕ) (x : ℂ) := tick P x (f (3*a+2)) - tick P x (f (3*a)) ≤ 2*D
  have hc (x : ℂ) (hx : x ∈ A) : r ≤ 2*((range r).filter (fun a => R a x)).card :=
    short_count (i := i) (fun k => tick P x (f k))
      (fun k hk => (h.meet x hx k hk).2.1) (fun k hk => (h.meet x hx k hk).2.2)
      (h.inc x hx)
  have hs := sum_le_sum hc
  rw [sum_const_nat (m := r) (fun _ _ => rfl),← mul_sum,Nat.mul_comm A.card] at hs
  apply hs.trans
  apply Nat.mul_le_mul_left
  exact le_of_eq (by
    calc
      _ = ∑ x ∈ A, ∑ a ∈ range r, if R a x then 1 else (0 : ℕ) := by simp
      _ = ∑ a ∈ range r, ∑ x ∈ A, if R a x then 1 else (0 : ℕ) := sum_comm
      _ = _ := by simp [R,retained,mass])

theorem records :
    (observations (range r) (triples f) (retained P A D f)).card ≤
      D*r*((2*D+1)*(2*D+1)) := by
  let S := entries (range r) (retained P A D f)
  let t (e : ℕ × ℂ) (k : ℕ) := tick P e.2 (f (3*e.1+k))
  let code (e : ℕ × ℂ) := (t e 0, t e 1 - t e 0, t e 2 - t e 0)
  let W := Ico i (i+D*r) ×ˢ (range (2*D+1) ×ˢ range (2*D+1))
  have mem (e : ℕ × ℂ) (he : e ∈ S) :
      e.1 < r ∧ e.2 ∈ A ∧ t e 2 - t e 0 ≤ 2*D := by
    obtain ⟨ha,hb⟩ := entry.mp he
    exact ⟨mem_range.mp ha,(mem_filter.mp hb).1,(mem_filter.mp hb).2⟩
  have inc (e : ℕ × ℂ) (he : e ∈ S) :
      t e 0 < t e 1 ∧ t e 1 < t e 2 := by
    obtain ⟨ha,hb,_⟩ := mem e he
    exact ⟨h.inc _ hb _ _ (by omega) (by omega),h.inc _ hb _ _ (by omega) (by omega)⟩
  have hW : S.image code ⊆ W := by
    intro z hz
    obtain ⟨e,he,rfl⟩ := mem_image.mp hz
    obtain ⟨ha,hb,hc⟩ := mem e he
    obtain ⟨h₁,h₂⟩ := inc e he
    exact mem_product.mpr ⟨mem_Ico.mpr (h.meet e.2 hb (3*e.1+0) (by omega)).2,
      mem_product.mpr ⟨mem_range.mpr (show t e 1 - t e 0 < 2*D+1 by omega),
        mem_range.mpr (show t e 2 - t e 0 < 2*D+1 by omega)⟩⟩
  have hsame : ∀ e ∈ S, ∀ d ∈ S, code e = code d →
      record (triples f) e = record (triples f) d := by
    intro e he d hd hcd
    obtain ⟨ha,hb,_⟩ := mem e he
    obtain ⟨hc,hd',_⟩ := mem d hd
    obtain ⟨h₁,h₂⟩ := inc e he
    obtain ⟨h₃,h₄⟩ := inc d hd
    have heq (k : ℕ) (hk : k < 3) (ht : t e k = t d k) :
        ray (f (3*e.1+k)-e.2) = ray (f (3*d.1+k)-d.2) :=
      reverse_ray (h.sub hb) (h.mem (3*e.1+k) (by omega))
        (h.sub hd') (h.mem (3*d.1+k) (by omega))
        (h.meet _ hb (3*e.1+k) (by omega)).1 (h.meet _ hd' (3*d.1+k) (by omega)).1 ht
    obtain ⟨h₀,h₅⟩ := Prod.mk.inj hcd
    obtain ⟨h₅,h₆⟩ := Prod.mk.inj h₅
    exact Prod.ext (heq 0 (by decide) h₀)
      (Prod.ext (heq 1 (by decide) (by omega)) (heq 2 (by decide) (by omega)))
  have hcard : (S.image (record (triples f))).card ≤ (S.image code).card := by
    have hpre : ∀ z ∈ S.image code, ∃ e ∈ S, code e = z := fun _ hz => mem_image.mp hz
    choose! g hg he using hpre
    apply card_le_card_of_surjOn (fun z => record (triples f) (g z))
    intro z hz
    obtain ⟨e,he',rfl⟩ := mem_image.mp hz
    have hz' := mem_image_of_mem code he'
    exact ⟨code e,hz',hsame _ (hg _ hz') _ he' (he _ hz')⟩
  rw [← entries_image]
  exact hcard.trans ((card_le_card hW).trans_eq (by simp [W]))

end Sheet

theorem rectangular_gain (hp : Regular P) (ha : A ⊆ P) (hb : B ⊆ P)
    (hs : still P B i (i+D*r)) (hna : A.card = 3*r) (hnb : B.card = 3*r)
    (hc : ∀ x ∈ A, ∀ y ∈ B, meeting P i (i+D*r) y x)
    (hn : linearLimit 6 4 (budget D) < 6*r) :
    ∃ X ⊆ A ∪ B, OnConic X ∧ 6*r ≤ factor D * X.card ∧
      (A ∩ X).Nonempty ∧ 2*r ≤ factor D * (B ∩ X).card := by
  have hr : 0 < r := by omega
  have hab : Disjoint A B := disjoint_left.mpr (fun x hx hy => (lt_irrefl _) (hc x hx x hy).1)
  have hn' : (A ∪ B).card = 6*r := by
    rw [card_union_of_disjoint hab,hna,hnb]
    omega
  obtain ⟨f,hf,ho⟩ := reverse_team hp hb i
  rw [hnb] at hf ho
  have hne (k l : ℕ) (hk : k < l) (hl : l < 3*r) : f k ≠ f l := fun e =>
    (ho k l hk hl).ne (congrArg (place P i) e.symm)
  have hw : Sheet P A i r D f := ⟨ha,fun k hk => hb (hf k hk),
    fun x hx k hk => contact_iff.mpr (hc x hx _ (hf k hk)),fun x hx k l hkl hl =>
      by
        rw [tick_symm P x (f k),tick_symm P x (f l)]
        exact tick_column hp hb hs (hf l hl) (hf k (hkl.trans hl)) (ha hx)
          (hc x hx _ (hf l hl)) (hc x hx _ (hf k (hkl.trans hl))) (ho k l hkl hl)⟩
  have cfg : Observers.Sample (A ∪ B) (range r) (triples f) (retained P A D f) := by
    refine ⟨hp.gen.mono (union_subset ha hb),?_,?_,?_,?_⟩
    · intro a ha'
      have hlt := mem_range.mp ha'
      exact ⟨mem_union_right _ (hf _ (by omega)),mem_union_right _ (hf _ (by omega)),
        mem_union_right _ (hf _ (by omega)),hne _ _ (by omega) (by omega),
        hne _ _ (by omega) (by omega),hne _ _ (by omega) (by omega)⟩
    · intro a ha' b hb' he
      have ha₀ := mem_range.mp ha'
      have hb₀ := mem_range.mp hb'
      have he' : f (3*a) = f (3*b) := congrArg Tri.a he
      rcases lt_trichotomy a b with h|h|h
      · exact False.elim (hne _ _ (by omega) (by omega) he')
      · exact h
      exact False.elim (hne _ _ (by omega) (by omega) he'.symm)
    · intro a _ x hx
      exact mem_union_left _ (mem_filter.mp hx).1
    intro a ha' x hx
    have hlt := mem_range.mp ha'
    have h₀ (k : ℕ) (hk : k < 3*r) : x ≠ f k :=
      fun e => disjoint_left.mp hab (mem_filter.mp hx).1 (e ▸ hf _ hk)
    simpa only [Tri.pts,triples,mem_insert,mem_singleton,not_or] using
      (show x ≠ f (3*a) ∧ x ≠ f (3*a+1) ∧ x ≠ f (3*a+2) from
        ⟨h₀ _ (by omega),h₀ _ (by omega),h₀ _ (by omega)⟩)
  have hd : (range r).card * (A ∪ B).card ≤ 4 * mass (range r) (retained P A D f) := by
    have H := hw.density
    rw [hna] at H
    rw [hn',card_range]
    linarith only [H]
  have hb₀ : (A ∪ B).card ≤ 6 * (range r).card := by rw [hn',card_range]
  have hk : (observations (range r) (triples f) (retained P A D f)).card ≤
      budget D * (A ∪ B).card := by
    apply hw.records.trans
    rw [hn']
    exact (show _ = budget D * r by unfold budget;ring).le.trans (Nat.mul_le_mul_left _ (by omega))
  obtain ⟨X,hX,hQ,hq⟩ := direction_joint_observations cfg hd hb₀ hk (hn'.symm ▸ hn)
  refine ⟨X,hX,hQ,?_,?_,?_⟩
  · have hq' := hq.trans (Nat.mul_le_mul_left _ (onTrace_bound ..))
    rw [card_range,hn'] at hq'
    apply Nat.le_of_mul_le_mul_left _ hr
    exact hq'.trans_eq (by unfold factor;ring)
  · by_contra hem
    have hz (a : ℕ) : (retained P A D f a ∩ X).card = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hy,hx'⟩ := mem_inter.mp hx
      exact hem ⟨x,mem_inter.mpr ⟨(mem_filter.mp hy).1,hx'⟩⟩
    simp only [onTrace,hz,sum_const_zero,mul_zero,card_range,hn'] at hq
    exact (Nat.mul_pos hr (show 0 < 6*r by omega)).not_ge hq
  let S := contained (range r) (triples f) X
  have hS : S.card ≤ (B ∩ X).card := by
    apply card_le_card_of_injOn (fun a => f (3*a))
    · intro a ha'
      obtain ⟨h,h'⟩ := mem_filter.mp ha'
      have hu := mem_range.mp h
      exact mem_inter.mpr ⟨hf _ (by omega),h' (by simp [triples,Tri.pts])⟩
    intro a ha' b hb' h
    have hu := mem_range.mp (mem_filter.mp ha').1
    have hv := mem_range.mp (mem_filter.mp hb').1
    rcases lt_trichotomy a b with hh|hh|hh
    · exact False.elim (hne _ _ (by omega) (by omega) h)
    · exact hh
    exact False.elim (hne _ _ (by omega) (by omega) h.symm)
  have hcount : onTrace (range r) (triples f) (retained P A D f) X ≤
      (B ∩ X).card * (3*r) := by
    have hi (a : ℕ) (_ : a ∈ S) : (retained P A D f a ∩ X).card ≤ 3*r :=
      (card_le_card inter_subset_left).trans ((card_filter_le A _).trans_eq hna)
    have hh := sum_le_sum hi
    rw [sum_const_nat (m := 3*r) (fun _ _ => rfl)] at hh
    exact hh.trans (Nat.mul_le_mul_right _ hS)
  have hq' := hq.trans (Nat.mul_le_mul_left _ hcount)
  rw [card_range,hn'] at hq'
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 3*r)
  unfold factor
  linarith only [hq']

end Reverse
end Directions.Wiring.Sectors
