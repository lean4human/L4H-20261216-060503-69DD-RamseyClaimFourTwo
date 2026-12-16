import Target
import Mathlib.Tactic

open Finset

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro n m N T hT src dst harc C p hC hdisj L hcap hgood Q hQ
  have hp0 : ∀ i z, 0 ≤ p i z := fun i z => ((hC i).2.1 z).1
  have hL0 : ∀ i, 0 ≤ L i := fun i => mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  clear_value L
  obtain ⟨U, hU⟩ : ∃ U, U = ramseyHallNeighborhood T C Q := ⟨_, rfl⟩
  rw [← hU]
  have hUm : ∀ z, z ∈ U ↔ ∃ w ∈ Q, ramseyHallNeighbor T C w z := fun z => by
    rw [hU, ramseyHallNeighborhood, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  have hfix : ∀ a x y, Sum.inr (a, x, y) ∈ Q → x ∈ C (src a) ∧ y ∈ C (dst a) := by
    intro a x y h
    have := hQ h
    rw [ramseyHallFixtures, Finset.mem_filter] at this
    exact this.2
  have h1 : Q.toLeft.card * 2 ≤ U.card := by
    rw [← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_congr rfl fun i _ => (hC i).1,
      ← Finset.card_biUnion fun i _ j _ hij => hdisj i j hij]
    refine Finset.card_le_card fun z hz => ?_
    obtain ⟨i, hi, hz⟩ := Finset.mem_biUnion.1 hz
    exact (hUm z).2 ⟨Sum.inl i, Finset.mem_toLeft.1 hi, hz⟩
  obtain ⟨F, hF⟩ : ∃ F : Fin n → Fin N → Finset (Fin m × Fin N), ∀ i x a,
      a ∈ F i x ↔ src a.1 = i ∧ Sum.inr (a.1, x, a.2) ∈ Q :=
    ⟨fun i x => Finset.univ.filter fun a => src a.1 = i ∧ Sum.inr (a.1, x, a.2) ∈ Q,
      fun i x a => by simp⟩
  have h2 : Q.toRight.card ≤ ∑ i, ∑ x ∈ C i, (F i x).card := by
    have hsub : Q.toRight ⊆ Finset.univ.biUnion fun i => (C i).biUnion fun x =>
        (F i x).image fun a => (a.1, x, a.2) := by
      rintro ⟨a, x, y⟩ h
      have h := Finset.mem_toRight.1 h
      exact Finset.mem_biUnion.2 ⟨src a, Finset.mem_univ _, Finset.mem_biUnion.2
        ⟨x, (hfix a x y h).1, Finset.mem_image.2 ⟨(a, y), (hF _ _ _).2 ⟨rfl, h⟩, rfl⟩⟩⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    exact Finset.sum_le_sum fun i _ => Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun x _ => Finset.card_image_le)
  have h3 : ∀ i, ∀ x ∈ C i, ((F i x).card : ℝ) ≤ L i / 4 * ∑ z ∈ U, p i z := by
    intro i x hx
    refine (hgood i x hx (F i x) fun a ha => ?_).trans ?_
    · have h := (hF i x a).1 ha
      rw [ramseyCandidateSlots, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, h.1, (hfix _ _ _ h.2).2⟩
    · refine mul_le_mul_of_nonneg_left ?_ (by linarith [hL0 i])
      rw [ramseyWeightOf]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun z _ _ => hp0 i z
      simp only [Finset.mem_filter] at hz
      obtain ⟨_, a, ha, hz⟩ := hz
      exact (hUm z).2 ⟨_, ((hF i x a).1 ha).2, hz⟩
  have h4 : (Q.toRight.card : ℝ) ≤ U.card / 2 := by
    calc (Q.toRight.card : ℝ) ≤ ((∑ i, ∑ x ∈ C i, (F i x).card : ℕ) : ℝ) := by exact_mod_cast h2
      _ = ∑ i, ∑ x ∈ C i, ((F i x).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ i, ∑ _x ∈ C i, L i / 4 * ∑ z ∈ U, p i z :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x hx => h3 i x hx
      _ = ∑ i, ∑ z ∈ U, L i * p i z / 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_const, (hC i).1, nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum]
          push_cast
          ring
      _ = ∑ z ∈ U, (∑ i, L i * p i z) / 2 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun z _ => (Finset.sum_div _ _ _).symm
      _ ≤ ∑ _z ∈ U, (1 : ℝ) / 2 := Finset.sum_le_sum fun z _ => by linarith [hcap z]
      _ = U.card / 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  have h5 : (Q.toLeft.card : ℝ) * 2 ≤ U.card := by exact_mod_cast h1
  have h6 : (Q.toLeft.card : ℝ) + Q.toRight.card = Q.card := by
    exact_mod_cast Finset.card_toLeft_add_card_toRight
  have : (Q.card : ℝ) ≤ U.card := by linarith
  exact_mod_cast this
