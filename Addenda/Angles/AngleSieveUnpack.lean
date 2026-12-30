module

public import Addenda.Angles.AngleSieveCut

/-!
# Decoding the homogenized subtraction without losing the anchor
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleSieve

open scoped Classical
open AngleGrid AngleRay
variable {ι : Type} {a i j k l : ι} {t : ℤ} {M N J K d u m n b : ℕ}
  {f g : ι → ℝ} {z v w : ι → ℤ}
open Matrix
variable {X Y q : Fin (n+1) → ℤ} {D : ℤ} {S : Finset (Fin (n+1) → ℤ)}
variable {s r c e : Fin (n+1)} {x : Fin (n+1) → ℤ} {y : Fin (n+1) → ℝ}

def pack (N : ℕ) (x : Fin (n+1) → ℤ) := Function.update x 0 (N:ℤ)

theorem pack_zero (N : ℕ) (x : Fin (n+1) → ℤ) : pack N x 0=(N:ℤ) := by simp [pack]
theorem pack_read (N : ℕ) (h : x 0=0) : readout (pack N x)=x := by
  ext i
  by_cases hi : i=0 <;> simp [readout,pack,hi,h]

theorem compare_packed (h : X 0=(N:ℤ)) (hn : 0<N) :
    0≤up (comparison s r c e t) ⬝ᵥ up X ↔
      fractions N (readout X) s + fractions N (readout X) r ≤
        fractions N (readout X) c + fractions N (readout X) e + t := by
  rw [comparison_read,read_get,read_get,read_get,read_get,grid_le hn]
  change (_:ℝ) ≤ _ + (t:ℝ)*(X 0:ℝ) ↔ _
  rw [h]
  norm_cast
  unfold slack rise
  constructor <;> intro hh <;> linarith

theorem grid_remainder (hx : X 0=(N:ℤ)) (hn : 0<N)
    (hy : Y 0=(M:ℤ)) (hm : 0<M) (hh : remainderSigns X Y) :
    onGrid 0 (fractions N (readout X)) M (readout Y) := by
  refine ⟨hm,by simp [readout],?_⟩
  intro i j k l t ht
  rw [←compare_packed hx hn,←compare_packed hy hm]
  exact hh _ (comparison_mem ht)

theorem grid_accepts (hx : X 0=(N:ℤ)) (hn : 0<N)
    (hy : Y 0=(M:ℤ)) (hm : 0<M) (hh : accepts (activeRows (rows n) (up X)) Y) :
    weakGrid 0 (fractions N (readout X)) M (readout Y) := by
  refine ⟨hm,by simp [readout],?_⟩
  intro i j k l t ht
  rw [←compare_packed hx hn,←compare_packed hy hm]
  exact fun h => hh _ (mem_filter.mpr ⟨comparison_mem ht,h⟩)

def splitAt (a : ι) (f : ι → ℝ) (N : ℕ) (z : ι → ℤ) (b : ℕ) :=
  ∃ M K : ℕ, N=M+K ∧ K≤b ∧ ∃ v w, z=v+w ∧ onGrid a f M v ∧ weakGrid a f K w

theorem split_index (hg : onGrid 0 y N x) (hl : (n+1)*2^n<N) :
    splitAt 0 y N x (2^n) := by
  have hb : ((n:ℤ)+1)*2^n<pack N x 0 := by rw [pack_zero];exact_mod_cast hl
  obtain ⟨Y,hY,hk,hw,hr⟩ := cut hb
  let K := (Y 0).toNat
  have hk' : Y 0=(K:ℤ) := (Int.toNat_of_nonneg hY.le).symm
  have hm : 0<K := by omega
  have he : K≤2^n := by exact_mod_cast (hk' ▸ hk : (K:ℤ)≤2^n)
  have hn : K<N := by
    apply lt_of_le_of_lt he
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) hl
  have hz : (pack N x-Y) 0=((N-K:ℕ):ℤ) := by
    rw [Pi.sub_apply,pack_zero,hk',Nat.cast_sub hn.le]
  have hu := grid_remainder (pack_zero N x) hg.1 hz (Nat.sub_pos_of_lt hn) hr
  have hv := grid_accepts (pack_zero N x) hg.1 hk' hm hw
  rw [pack_read N hg.2.1] at hu hv
  refine ⟨N-K,K,by omega,he,_,_,?_,⟨hu.1,hu.2.1,compose_eq hg.2.2 hu.2.2⟩,
    ⟨hv.1,hv.2.1,relax.join hg.2.2 hv.2.2⟩⟩
  ext i
  by_cases hi : i=0 <;> simp [readout,pack,hi,hg.2.1]

end AngleSieve

end Directions
