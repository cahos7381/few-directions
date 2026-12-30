module

public import Addenda.Asymptotics.Anti28Zero

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.Anti


variable {ι : Type*} {r : ℕ} {q a b : V} {F : V → ℝ} {S : Finset ι} {p : ι → V}

theorem tri.zero (q a : V) : tri q a a = 0 := by unfold tri; ring

theorem tri.swap (q a b : V) : tri q a b = -tri q b a := by unfold tri; ring

theorem tri.plucker (q a b y z : V) :
    tri q a y * tri q z b - tri q a z * tri q y b =
      -(tri q a b * tri q y z) := by
  unfold tri
  ring

/-- A nonzero r-form on a pencil has at most r distinct zeros. -/
theorem Pencil.count (hf : Pencil q r F) (hr : 1 ≤ r) (hb : F b ≠ 0)
    (hS : ∀ i∈S, F (p i) = 0)
    (hD : ∀ i∈S, ∀ j∈S, i≠j → tri q (p i) (p j) ≠ 0) :
    S.card ≤ r := by
  by_contra! hlt
  have hne (i : ι) (hi : i∈S) : tri q (p i) b ≠ 0 := by
    obtain ⟨j,hj,hij⟩ := exists_mem_ne (s:=S) (by omega) i
    intro he
    have hz : tri q (p i) (p j)^r * F b = 0 := by
      rw [← hf.form.homogeneous,cramer q (p i) (p j) b,he,zero_smul,add_zero,add_comm,
        hf.shift,hf.form.homogeneous,hS i hi,mul_zero]
    exact mul_ne_zero (pow_ne_zero _ (hD _ hi _ hj hij.symm)) hb hz
  obtain ⟨k,hk⟩ := card_pos.mp (show 0<S.card by omega)
  let a := p k
  let f := fun i => tri q a (p i) / tri q (p i) b
  have hin : Set.InjOn f ↑S := by
    intro i hi j hj he
    by_contra hn
    have he' := (div_eq_div_iff (hne i hi) (hne j hj)).mp he
    have hz := sub_eq_zero.mpr he'
    rw [tri.plucker] at hz
    exact neg_ne_zero.mpr (mul_ne_zero (hne k hk) (hD i hi j hj hn)) hz
  have hcard : r < (S.image f).card := by rwa [card_image_of_injOn hin]
  have ht : ∀ t∈S.image f, F (a+t • b) = 0 := by
    intro t h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have hv : tri q (p i) b ^ r * F (a+f i • b) = 0 := by
      calc
        _ = F (tri q (p i) b • a + tri q a (p i) • b) := by
          rw [← hf.form.homogeneous,smul_add,smul_smul]
          simp only [f,mul_div_cancel₀ _ (hne i hi)]
        _ = F (tri q a b • p i) := by
          rw [cramer q a b (p i),add_assoc,add_comm (tri (p i) a b • q),hf.shift]
        _ = 0 := by rw [hf.form.homogeneous,hS i hi,mul_zero]
    exact (mul_eq_zero.mp hv).resolve_left (pow_ne_zero _ (hne i hi))
  exact hb (hf.chart (hne k hk) ((pencil_line hf.form a b).vanish hcard ht) b)

/-- Homogeneous general position for three-coordinate projective samples. -/
def NoThree (p : ι → V) : Prop :=
  ∀ i j k, i≠j → i≠k → j≠k → tri (p i) (p j) (p k) ≠ 0

variable {T : ι → V → ℝ}

theorem Rows.zeros (ht : Rows p r T) (hg : NoThree p) (hr : 1 ≤ r)
    (hn : ∃ i Y, T i Y ≠ 0) (hz : ∀ i∈S, ∀ Y, T i Y = 0) : S.card ≤ r := by
  obtain ⟨i,Y,hY⟩ := hn
  have hi {j : ι} (hj : j∈S) : i≠j := by
    intro he
    exact hY (hz i (he ▸ hj) Y)
  apply Pencil.count (p:=p) (F:=T i) (q:=p i)
    ⟨ht.form i,ht.shift i⟩ hr hY
  · exact fun j hj => by rw [ht.swap,hz j hj,mul_zero]
  exact fun j hj k hk hjk => hg i j k (hi hj) (hi hk) hjk

end Directions.Anti

