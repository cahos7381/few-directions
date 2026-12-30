module

public import Addenda.Asymptotics.BadSecant

/-!
# An absolute bound for unavailable contacts on every represented non-polygon axis
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Tangencies

open Atoms Frequency
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a b c : Mark} {W : ℂ → ℕ}

def capB (h : ℕ) := h.gcd (2*223092870) * 11^3

def limit : ℕ := 2*223092870*11^3

theorem limit_le (h : ℕ) : capB h ≤ limit :=
  Nat.mul_le_mul_right _ (Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right ..))

theorem fibre_gcd (hh : 0 < h) (ha : A ⊆ roots h) (ht : t ≠ 0) (k : ℕ) (z : ℂ) :
    (A.filter fun x => (x/t)^k = z).card ≤ h.gcd k := by
  rcases (A.filter fun x => (x/t)^k = z).eq_empty_or_nonempty with e|⟨y,hy⟩
  · simp [e]
  obtain ⟨hy,he⟩ := mem_filter.mp hy
  have hn := unit_ne (roots_unit hh (ha hy))
  have hp : 0 < h.gcd k := Nat.gcd_pos_of_pos_left _ hh
  refine le_trans ?_ (card_roots hp).le
  apply card_le_card_of_injOn (· / y)
  · intro x hx
    obtain ⟨hx,hu⟩ := mem_filter.mp hx
    have h₁ : x/y ∈ roots h := by
      rw [div_eq_mul_inv]
      exact mul_mem_roots hh (ha hx) (inv_mem_roots hh (ha hy))
    have h₂ : (x/y)^k = 1 := by
      rw [←div_div_div_cancel_right₀ ht,div_pow,hu,←he,div_self (pow_ne_zero _ (div_ne_zero hn ht))]
    rw [mem_coe,mem_roots hp]
    exact orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_gcd
      (orderOf_dvd_of_pow_eq_one ((mem_roots hh).mp h₁)) (orderOf_dvd_of_pow_eq_one h₂))
  intro a _ b _ e
  exact (div_left_inj₀ hn).mp e

theorem Frame.tally {F : Frame} (hh : 0 < h) (ha : A ⊆ roots h)
    (hX : ∀ x ∈ A, (x/F.origin)^k ∈ F.cube n m) :
    A.card ≤ h.gcd k * (2*n+1)^3 :=
  (card_le_mul_card_image_of_maps_to hX _ (fun z _ => fibre_gcd hh ha F.nz k z)).trans
    (Nat.mul_le_mul_left _ (F.size ..))

theorem with_ref (g : Ref h K p Y (productOf Y)) (hv : Even h) (hp : p ∉ roots h) (hy : Y.card = 4) :
    (blocked h p).card ≤ capB h := by
  obtain ⟨F,hf⟩ := Frame.exists_chart g.pos g.sub hy
  have hk : covers 223092870 (6*Y.card) := by rw [hy];exact cover24
  exact Frame.tally g.pos (filter_subset ..) (fun _ hx => power g hf hv hp hx hk)

theorem reference (a : Hidden.Pair P (roots h) u h) (hp : code u ∉ roots h)
    (he : extra (roots h) (code u) ≠ 0) :
    ∃ Y, Y.card = 4 ∧ Ref h 200560490130 (code u) Y (productOf Y) := by
  have ht := (Spectrum.excess a hp).1
  rw [ht,←Triple.test_eq (as_pair a) (by rw [card_roots a.pos];have := a.large;omega)
    (Subset.refl _)] at he
  obtain ⟨Y,hy⟩ := card_pos.mp (Nat.pos_of_ne_zero he)
  obtain ⟨hs,hc,_⟩ := mem_rem.mp hy
  have ha : 5 ≤ (roots h).card := by rw [card_roots a.pos];have := a.large;omega
  exact ⟨Y,hc,a.pos,by decide,hs,products a.pos hs,by rw [hc];exact full_cover,
    (as_pair a).whole ha hy,(as_pair a).sum_ne ha hy⟩

theorem bound (a : Hidden.Pair P (roots h) u h) (hp : code u ∉ roots h)
    (he : extra (roots h) (code u) ≠ 0) : (blocked h (code u)).card ≤ capB h := by
  obtain ⟨Y,hy,g⟩ := reference a hp he
  exact with_ref g a.even hp hy

end Tangencies

end Trace

end Directions
