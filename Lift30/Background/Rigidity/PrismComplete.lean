module

public import Lift30.Background.Rigidity.PrismSharp

/-!
# The low spectrum at every ambient order, including both boundary cases
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Rim

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run
variable {P Q S V R A B C U W T : Finset ℂ} {F L : PlaneMap}
  {x y z v w u a b c g p q α β δ : ℂ} {i j k l h n m N r t d : ℕ}

def Close (n t : ℕ) :=
  (Even n ∧ 2*t≤n) ∨ (Odd n ∧ ∃ p, Nat.Prime p ∧ Odd p ∧ p∣n-1 ∧ t≤(n-1)/p+1)

def LowSpectrum (n m t N : ℕ) :=
  (N=m ∧ n≤m) ∨ (N=m+2 ∧ m+4=2*n ∧ Close n t) ∨
    (m+2<N ∧ Run.FitsLow n m t N)

theorem close_iff (hn : 5≤n) (hg : IsPrimitiveRoot g (2*n-2)) :
    Run.Has g (2*n-2) n (2*n-4) t ↔ Close n t := by
  rcases Nat.even_or_odd n with he|ho
  · have ho := mt Nat.not_even_iff_odd.mpr (not_not.mpr he)
    rw [near_even hn he hg,Close]
    simp [he,ho]
  have he := Nat.not_even_iff_odd.mpr ho
  rw [near_odd hn ho hg,Close]
  simp [he,ho]

theorem thin (hn : 5≤n) (hm : m+4≤2*n) (hN : m<N) (hh : N≤m+2)
    (ht : Run.Order n m N) : N=m+2 ∧ m+4=2*n := by
  rcases hm.eq_or_lt with he|he
  · have ht' : Run.Order n (2*n-4) N := by rw [show 2*n-4=m by omega];exact ht
    rcases (jamison_four_orders hn).mp ht' with h|⟨h,-,-⟩ <;> omega
  rcases (jamison_ellipse_orders hn (by omega : m+5≤2*n)).mp ht with
    ⟨h,-⟩|⟨-,h,k,-,hs,hl,hd⟩
  · omega
  have := Nat.le_of_dvd (by omega : 0<N-m) (Nat.dvd_sub hd
    (show h∣m by rw [hs];exact dvd_mul_left ..))
  omega

theorem low_complete (hn : 5≤n) (ht : 2≤t) (hl : t≤n) (hm : m+4≤2*n)
    (hp : 0<N) (hg : IsPrimitiveRoot g N) :
    Run.Has g N n m t ↔ LowSpectrum n m t N := by
  constructor
  · intro ha
    obtain ⟨S,-,-,hs,hm',he⟩ := host_exact hn ht hp hg ha
    have hx := he.fits.count hp
    have hb := he.fits.size hp
    rcases (show m≤N by omega).eq_or_lt with h|h
    · exact .inl ⟨by omega,by omega⟩
    by_cases hN : m+2<N
    · exact .inr (.inr ⟨hN,low_needed ht hm hN hg ha⟩)
    obtain ⟨hh,hv⟩ := thin hn hm h (by omega) ⟨S,hs,hm',he⟩
    refine .inr (.inl ⟨hh,hv,?_⟩)
    rw [show N=2*n-2 by omega] at hg ha
    rw [show m=2*n-4 by omega] at ha
    exact (close_iff hn hg).mp ha
  rintro (⟨rfl,hs⟩|⟨he,hv,hc⟩|⟨hN,hf⟩)
  · obtain ⟨hc,-,hv⟩ := Phase.short_arc hg (by omega : 3≤n) hs (by omega)
    exact ⟨arc g n,arc_sub hg hp n,image_mono _ (range_mono hl),hc,hv⟩
  · rw [show N=2*n-2 by omega] at hg ⊢
    rw [show m=2*n-4 by omega]
    exact (close_iff hn hg).mpr hc
  exact (Run.low_iff hn ht hm hN hg).mpr hf

theorem dense_step (hs : S⊆roots N) (hp : 0<N) (hn : N<2*S.card)
    (hg : IsPrimitiveRoot g N) : ∃ x∈S, g*x∈S := by
  have ht := shift_roots hp ((mem_roots hp).mpr hg.pow_eq_one) hs
  have hh : ¬Disjoint S (shift g S) := by
    intro h
    have := card_le_card (union_subset hs ht)
    rw [card_union_of_disjoint h,shift_size (hg.ne_zero hp.ne'),card_roots hp] at this
    omega
  obtain ⟨z,hz,hy⟩ := not_disjoint_iff.mp hh
  obtain ⟨x,hx,rfl⟩ := mem_shift.mp hy
  exact ⟨x,hx,hz⟩

theorem dense_two (hp : 0<N) (hn : N<2*n) (hg : IsPrimitiveRoot g N)
    (hc : P.card=n) (hm : (lines P).card=m) (ht : FitsOrder P N) :
    Run.Has g N n m 2 := by
  obtain ⟨F,hF⟩ := ht
  have he : (P.image F).card=n := by rw [card_image_of_injective _ F.injective,hc]
  obtain ⟨x,hx,hy⟩ := dense_step hF hp (by omega) hg
  have hnz := unit_ne (roots_unit hp (hF hx))
  refine ⟨_,shift_roots hp (inv_mem_roots hp (hF hx)) hF,?_,
    by rw [shift_size (inv_ne_zero hnz),he],?_⟩
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_arc.mp hz
    interval_cases i
    · exact mem_shift.mpr ⟨_,hx,by rw [inv_mul_cancel₀ hnz,pow_zero]⟩
    exact mem_shift.mpr ⟨_,hy,by rw [mul_comm g,inv_mul_cancel_left₀ hnz,pow_one]⟩
  rw [shift_lines (inv_ne_zero hnz),card_lines,card_codes_affine,←card_lines,hm]

theorem order_two (hn : 5≤n) (hp : 0<N) (hg : IsPrimitiveRoot g N)
    (hr : m+4≤2*n ∨ N<2*n) : Run.Order n m N ↔ Run.Has g N n m 2 := by
  constructor
  · rintro ⟨P,hc,hl,hx⟩
    by_cases hs : N<2*n
    · exact dense_two hp hs hg hc hl hx.fits
    exact (jamison_runs_order hn (hr.resolve_right hs) (by omega) hg).mp ⟨P,hc,hl,hx⟩
  intro h
  obtain ⟨S,-,-,hc,hm,he⟩ := host_exact hn le_rfl hp hg h
  exact ⟨S,hc,hm,he⟩

end Turn.Rim

end Directions
