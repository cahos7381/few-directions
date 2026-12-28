module

public import Directions.Conic.SectorRectangle
public import Directions.NearMinimum.Concentration
public import Directions.Conic.JamisonBlocks
public import Directions.Conic.TenthLinear

/-!
From a rectangular block to a conic of linear size inside that block.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.Wiring.Sectors

open Views.Spread Observers
variable {P A B : Finset ℂ} {i j r D : ℕ} {x y u v : ℂ}

theorem enumerate_team (hp : Regular P) (hb : B ⊆ P) (i : ℕ) :
    ∃ f : ℕ → ℂ, (∀ k < B.card, f k ∈ B) ∧
      ∀ k l, k < l → l < B.card → place P i (f k) < place P i (f l) := by
  let Y := B.image (place P i)
  have hc : Y.card = B.card :=
    card_image_of_injOn ((hp.place_inj i).mono (coe_subset.mpr hb))
  have h : ∀ k, ∀ hk : k < B.card, ∃ y ∈ B, place P i y = Y.orderEmbOfFin hc ⟨k,hk⟩ :=
    fun k hk => mem_image.mp (Y.orderEmbOfFin_mem hc ⟨k,hk⟩)
  choose! f hf he using h
  refine ⟨f,hf,?_⟩
  intro k l hkl hl
  rw [he _ (hkl.trans hl), he _ hl]
  exact (Y.orderEmbOfFin hc).strictMono hkl

theorem ray_tick (hx : x ∈ P) (hy : y ∈ P) (hu : u ∈ P) (hv : v ∈ P)
    (hxy : x.re < y.re) (huv : u.re < v.re) (he : tick P x y = tick P u v) :
    ray (y-x) = ray (v-u) := by
  rw [ray_eq_iff (sub_ne_zero.mpr (ne_of_apply_ne _ hxy.ne'))
    (sub_ne_zero.mpr (ne_of_apply_ne _ huv.ne')), ← slope_code hxy, ← slope_code huv]
  exact congrArg wrap (Grid.rank_inj _ (slope_mem hx hy hxy) (slope_mem hu hv huv) he)

theorem short_count (f : ℕ → ℕ) (lo : ∀ k < 3*r, i ≤ f k)
    (hi : ∀ k < 3*r, f k < i+D*r)
    (inc : ∀ k l, k < l → l < 3*r → f k < f l) :
    r ≤ 2*((range r).filter (fun a => f (3*a+2)-f (3*a) ≤ 2*D)).card := by
  let t (a : ℕ) := f (3*a+2)-f (3*a)
  have hs (a : ℕ) (h : a < r) : i + (∑ b ∈ range (a+1), t b) ≤ f (3*a+2) := by
    induction a with
    | zero =>
      have h₁ := lo 0 (by omega)
      have h₂ := inc 0 2 (by omega) (by omega)
      simp [t]
      omega
    | succ a ih =>
      have h₁ := ih (by omega)
      have h₂ := inc (3*a+2) (3*(a+1)) (by omega) (by omega)
      have h₃ := inc (3*(a+1)) (3*(a+1)+2) (by omega) (by omega)
      rw [sum_range_succ]
      change i + (_ + (f (3*(a+1)+2) - f (3*(a+1)))) ≤ _
      omega
  by_cases hr : r = 0
  · exact hr.le.trans (Nat.zero_le _)
  have h₁ := hs (r-1) (by omega)
  rw [show r-1+1 = r by omega] at h₁
  have h₂ := hi (3*(r-1)+2) (by omega)
  let F := (range r).filter fun a => ¬ t a ≤ 2*D
  have h₃ : F.card * (2*D+1) ≤ ∑ a ∈ range r, t a := by
    calc
      _ = ∑ _ ∈ F, (2*D+1) := (sum_const_nat (fun _ _ => rfl)).symm
      _ ≤ ∑ a ∈ F, t a := sum_le_sum (fun a ha => Nat.lt_of_not_ge (mem_filter.mp ha).2)
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have h₄ : 2 * F.card < r := by
    by_contra! hn
    have h₅ := Nat.mul_le_mul_left D hn
    nlinarith only [h₁,h₂,h₃,h₅]
  have htot := card_filter_add_card_filter_not (s := range r) (fun a => t a ≤ 2*D)
  rw [card_range] at htot
  change ((range r).filter (fun a => t a ≤ 2*D)).card + F.card = r at htot
  change r ≤ 2*((range r).filter (fun a => t a ≤ 2*D)).card
  omega

def triples (f : ℕ → ℂ) (a : ℕ) : Tri :=
  ⟨f (3*a),f (3*a+1),f (3*a+2)⟩

def retained (P A : Finset ℂ) (D : ℕ) (f : ℕ → ℂ) (a : ℕ) : Finset ℂ :=
  A.filter fun x => tick P x (f (3*a+2)) - tick P x (f (3*a)) ≤ 2*D

structure Sheet (P A : Finset ℂ) (i r D : ℕ) (f : ℕ → ℂ) : Prop where
  sub : A ⊆ P
  mem : ∀ k < 3*r, f k ∈ P
  meet : ∀ x ∈ A, ∀ k < 3*r, meeting P i (i+D*r) x (f k)
  inc : ∀ x ∈ A, ∀ k l, k < l → l < 3*r → tick P x (f k) < tick P x (f l)

section
variable {f : ℕ → ℂ} (h : Sheet P A i r D f)
include h

theorem Sheet.density :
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

theorem Sheet.records :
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
      ray_tick (h.sub hb) (h.mem (3*e.1+k) (by omega))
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

end

end Directions.Wiring.Sectors
