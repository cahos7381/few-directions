/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Inactive.CGRankAction

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! A packing bound for an action free away from one point. -/

namespace ComplexGap

namespace Rank

variable {S : Finset Chart} {G : Type*} [AddCommGroup G] {D E : Finset G}
  {A : Finset ℂ} {e n k d : ℕ}

theorem first_radius (P : ℕ → Prop) (hk : 0<k) (h₀ : ¬P 0) (hex : ∃ n, P n)
    (hf : ∀ n, ¬P n → (2*n)^d ≤ k) :
    ∃ n : ℕ, 0<n ∧ P n ∧ ¬P (n-1) ∧ n^d ≤ k := by
  let n := Nat.find hex
  have hn : P n := Nat.find_spec hex
  have hp : 0 < n := Nat.pos_of_ne_zero fun h => h₀ (h ▸ hn)
  have hu : ¬P (n-1) := Nat.find_min hex (by change n-1<n;omega)
  refine ⟨n,hp,hn,hu,?_⟩
  by_cases he : n=1
  · rw [he,one_pow];exact hk
  exact (Nat.pow_le_pow_left (by omega : n ≤ 2*(n-1)) _).trans (hf _ hu)

theorem survivor_bound {f : ℂ → ℂ} (h : Near A e f) (p : ℂ) :
    A.card-e-1 ≤ ((A.erase p).filter fun x => f x ∈ A).card := by
  let B := A.erase p
  let X := B.image f
  have hu : (X \ A).card ≤ e :=
    (card_le_card (sdiff_subset_sdiff (image_subset_image (erase_subset p A)) (Subset.refl _))).trans h.2
  have hv : (B.filter fun x => f x ∈ A).image f = X ∩ A := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
    intro hz
    obtain ⟨hz,hx⟩ := mem_inter.mp hz
    obtain ⟨x,hy,rfl⟩ := mem_image.mp hz
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hy,hx⟩)
  have he := card_sdiff_add_card_inter X A
  have hB : X.card = B.card := card_image_of_injective _ h.1
  have hl : A.card-1 ≤ B.card := by
    by_cases hp : p∈A
    · exact (card_erase_of_mem hp).symm.le
    rw [show B = A from erase_eq_of_notMem hp]
    omega
  rw [←hv,card_image_of_injective _ h.1,hB] at he
  change A.card-e-1 ≤ (B.filter fun x => f x ∈ A).card
  omega

theorem packing_free (M : Model S D) (h : Frame D E) (hk : 2≤A.card)
    (hn : ∀ a∈cube E n, Near A e (M.move (value E a)))
    (hc : 4*e < A.card) : (2*n)^E.card ≤ 4*A.card := by
  let C := cube E n
  let B := A.erase M.center
  let f (a : E → ℤ) (x : ℂ) := M.move (value E a) x
  have hu : C.card * (A.card-e-1) ≤ A.card*A.card := by
    calc
      _ = ∑ _a∈C, (A.card-e-1) := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ a∈C, (B.filter fun x => f a x ∈ A).card :=
        sum_le_sum fun a ha => survivor_bound (hn a ha) _
      _ = ∑ x∈B, (C.filter fun a => f a x ∈ A).card := by
        simp_rw [card_filter]
        rw [Finset.sum_comm]
      _ ≤ ∑ _x∈B, A.card := by
        apply sum_le_sum
        intro x hx
        have hf : Function.Injective (fun a => f a x) :=
          (M.free x (mem_erase.mp hx).1).comp h.free.injective
        apply card_le_card_of_injOn (fun a => f a x)
        · exact fun _ ha => (mem_filter.mp ha).2
        exact hf.injOn
      _ = B.card * A.card := by rw [sum_const,smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card (erase_subset _ _))
  rw [←cube_count]
  apply Nat.le_of_mul_le_mul_right _ (show 0<A.card-e-1 by omega)
  calc
    _ ≤ A.card*A.card := hu
    _ ≤ A.card*(4*(A.card-e-1)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

/-- Polynomial form of the lower bound, avoiding fractional powers. -/
def Lower (S : Finset Chart) (d : ℕ) : Prop :=
  ∃ C : ℕ, ∀ (A : Finset ℂ) (e : ℕ), 2 ≤ A.card →
    (∀ z∈S, Near A e (act z)) → A.card^(d-1) ≤ C*e^d

theorem lower (M : Model S D) (h : Frame D E) (hd : 0<E.card) : Lower S E.card := by
  obtain ⟨c,hc⟩ := M.uniform h.subset
  let L := 4*E.card*c
  refine ⟨L^E.card*4,?_⟩
  intro A e hk he
  have hex : ∃ n : ℕ, 4*A.card < (2*n)^E.card :=
    ⟨4*A.card+1,lt_of_lt_of_le (by omega : 4*A.card < 2*(4*A.card+1))
      (Nat.le_self_pow hd.ne' _)⟩
  obtain ⟨n,_,hn,_,hu⟩ :=
    first_radius (fun n => 4*A.card < (2*n)^E.card) (by omega : 0<4*A.card)
      (by simp [hd.ne']) hex (d:=E.card) (fun _ h => le_of_not_gt h)
  have hb : A.card ≤ 4*(E.card*(n*(c*e))) := by
    by_contra! ht
    exact hn.not_ge (packing_free M h hk
      (fun a ha => M.move_cube (fun g hg => hc g hg A e he) ha) ht)
  have hv : A.card ≤ L*n*e := by
    rw [show L*n*e = 4*(E.card*(n*(c*e))) by unfold L;ring]
    exact hb
  apply Nat.le_of_mul_le_mul_right _ (show 0<A.card by omega)
  calc
    _ = A.card^E.card := by rw [←pow_succ,Nat.sub_add_cancel hd]
    _ ≤ (L*n*e)^E.card := Nat.pow_le_pow_left hv _
    _ = L^E.card * n^E.card * e^E.card := by rw [mul_pow,mul_pow]
    _ ≤ L^E.card * (4*A.card) * e^E.card :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)
    _ = _ := by ring

end Rank

end ComplexGap

end Directions.Critical
