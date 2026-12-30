module

public import Addenda.Results.PeakClean

/-!
# Retaining a prescribed direction and avoiding old directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Peak

open Third LinearBound Trim Duo Radius Conductor Chord

variable {h k n m a i j : ℕ} {x y z p q d : ℂ} {A B T U V S P Q : Finset ℂ}

theorem Base.axis (b : Base z h) : advance z (conj z) ∈ roots h := by
  rw [advance,(b.long.flat b.unit (by rw [norm_conj,b.unit])).mpr (Or.inr rfl)]
  exact (mem_roots b.pos).mpr (one_pow _)

theorem Base.rotated (b : Base z h) : advance z (z^2) ∈ roots h := by
  have ht : code (z^2+1+z) = z^2 := by
    rw [code,div_eq_iff (by simpa only [map_ne_zero] using b.long.nonzero b.unit (roots_unit b.pos b.rot)),map_add,map_add,map_one,map_pow]
    linear_combination -(z*conj z+z+1)*unit_conj b.unit
  rw [advance,ht]
  exact b.rot

theorem Base.enough (b : Base z h) (hS : S ⊆ roots h) :
    S.card ≤ (((S.image (advance z)) \ roots h).erase (advance z 1) |>.erase
      (advance z z)).card + 8 := by
  have hr : Arc (roots h) h := ⟨b.pos,1,norm_one,fun x hx => mem_image.mpr ⟨x,hx,one_mul _⟩⟩
  have ho : ‖-(1+z)‖ ≠ 1 := by rw [norm_neg];exact b.long.out b.unit
  have h₁ := (hr.side hS).odd_loss b.odd (neg_ne_zero.mpr b.plus) ho
  have h₂ := (hr.side hS).odd_old hr b.odd (neg_ne_zero.mpr b.plus) ho
  have he : fan (-(1+z)) = advance z := by
    funext x
    rw [advance,fan,sub_neg_eq_add,add_assoc]
  rw [he] at h₁ h₂
  have := card_sdiff_add_card_inter (S.image (advance z)) (roots h)
  simp only [card_erase_eq_ite]
  split_ifs <;> omega

theorem lift_image {f : ℂ → ℂ} (hS : B ⊆ S.image f) :
    ∃ V ⊆ S, Set.InjOn f ↑V ∧ V.card = B.card ∧ ∀ x ∈ V, f x ∈ B := by
  choose! g hg using fun d (hd : d ∈ B) => mem_image.mp (hS hd)
  have hi : Set.InjOn g ↑B := fun a ha b hb he =>
    (hg _ ha).2.symm.trans ((congrArg f he).trans (hg _ hb).2)
  refine ⟨B.image g,image_subset_iff.mpr (fun d hd => (hg d hd).1),?_,
    card_image_of_injOn hi,?_⟩
  · intro x hx y hy he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    rw [(hg _ hi).2,(hg _ hj).2] at he
    rw [he]
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  rwa [(hg _ hi).2]

theorem enough_vertices (hh : 0 < h) (ho : Odd h)
    (hl : a+4 ≤ h) (hg : 2 ≤ k → a+6 ≤ h) :
    ∃ S ⊆ roots h, a+4 ≤ S.card ∧
      ∀ x ∈ S, x ≠ 1 → 2 ≤ k → free x := by
  by_cases hk : 2 ≤ k
  · have ht : 1 ∈ roots 3 := (mem_roots (by decide)).mpr (one_pow _)
    let T := (roots 3).erase 1
    have hc : T.card = 2 := by rw [show T = _ from rfl,card_erase_of_mem ht,card_roots (by decide)]
    refine ⟨roots h \ T,sdiff_subset,?_,?_⟩
    · have := card_sdiff_add_card_inter (roots h) T
      have := card_le_card (show roots h ∩ T ⊆ T from inter_subset_right)
      have := card_roots hh
      have := hg hk
      omega
    intro x hx hn _ he
    obtain ⟨hx,hn'⟩ := mem_sdiff.mp hx
    apply hn'
    apply mem_erase.mpr
    refine ⟨hn,(mem_roots (by decide)).mpr ?_⟩
    have hz : ((x^3)^2) = 1 := (pow_mul x 3 2).symm.trans he
    have hf : (x^3)^h = 1 := by rw [pow_right_comm,(mem_roots hh).mp hx,one_pow]
    simpa only [pow_one] using Conductor.lower (h := 1) hf
      (Nat.coprime_two_left.mpr ho) (by rw [one_mul];exact hz)
  exact ⟨roots h,Subset.refl _,by rwa [card_roots hh],fun _ _ _ h => (hk h).elim⟩

structure Pick (U : Finset ℂ) (z : ℂ) (h k : ℕ) : Prop extends Base z h where
  sub : U ⊆ roots h
  keep : z ∈ U
  drop : 1 ∉ U
  clear : ∀ x ∈ U, 2 ≤ k → free x
  fresh : ∀ x ∈ U, advance z x ∉ roots h
  inj : Set.InjOn (advance z) ↑U

theorem Base.select (b : Base z h) (ha : 4 ≤ a) (hl : a+4 ≤ h)
    (hg : 2 ≤ k → a+6 ≤ h) : ∃ U, Pick U z h k ∧ U.card+3 = a := by
  obtain ⟨S,hS,hc,hf⟩ := enough_vertices b.pos b.odd hl hg
  let R := ((S.image (advance z) \ roots h).erase (advance z 1)).erase (advance z z)
  have ht : a-4 ≤ R.card := by
    have := b.enough hS
    unfold R
    omega
  obtain ⟨B,hB,hb⟩ := exists_subset_card_eq ht
  obtain ⟨V,hV,hi,he,hm⟩ := lift_image
    (hB.trans ((erase_subset ..).trans ((erase_subset ..).trans sdiff_subset)))
  have h₀ (x) (hx : x ∈ V) : advance z x ≠ advance z z ∧
      advance z x ≠ advance z 1 ∧ advance z x ∉ roots h := by
    have hh := hB (hm x hx)
    simp only [R,mem_erase,mem_sdiff] at hh
    tauto
  have hz : z ∉ V := fun h => (h₀ z h).1 rfl
  have h₁ : 1 ∉ V := fun h => (h₀ 1 h).2.1 rfl
  refine ⟨insert z V,⟨b,insert_subset b.mem (hV.trans hS),mem_insert_self ..,
    fun h => (mem_insert.mp h).elim b.no_one.symm h₁,?_,?_,?_⟩,?_⟩
  · intro x hx H
    rcases mem_insert.mp hx with rfl|hx
    · exact b.free
    exact hf x (hV hx) (fun h => h₁ (h ▸ hx)) H
  · intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact b.next
    exact (h₀ x hx).2.2
  · intro x hx y hy hyx
    rcases mem_insert.mp hx with rfl|hx' <;> rcases mem_insert.mp hy with rfl|hy'
    · rfl
    · exact ((h₀ _ hy').1 hyx.symm).elim
    · exact ((h₀ _ hx').1 hyx).elim
    exact hi hx' hy' hyx
  rw [card_insert_of_notMem hz,he,hb]
  omega

end Peak

end Directions
