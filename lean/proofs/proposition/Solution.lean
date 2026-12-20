import Target

private def c4c93_z : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | 2 => 0
  | _ => -1

private noncomputable def c4c93_x (i : ℕ) : Polynomial ℝ :=
  Polynomial.C (c4c93_z i : ℝ)

private lemma c4c93_hyp :
    ∀ i r : ℕ, i ≤ r → ∀ k : ℕ,
      0 ≤ (c4c93_x (i + 1) * c4c93_x r - c4c93_x i * c4c93_x (r + 1)).coeff k := by
  intro i r hir k
  have hpoly :
      c4c93_x (i + 1) * c4c93_x r - c4c93_x i * c4c93_x (r + 1) =
        Polynomial.C ((c4c93_z (i + 1) * c4c93_z r - c4c93_z i * c4c93_z (r + 1) : ℤ) : ℝ) := by
    simp [c4c93_x]
  rw [hpoly, Polynomial.coeff_C]
  split_ifs
  · norm_cast
    rcases i with _ | _ | _ | i <;> rcases r with _ | _ | _ | r <;>
      simp [c4c93_z] <;> omega
  · exact le_rfl

private lemma c4c93_eval_hsymm (m d : ℕ) :
    MvPolynomial.eval (fun t : Fin m => c4c93_x (t.val + 1))
      (MvPolynomial.hsymm (Fin m) (Polynomial ℝ) d) =
    Polynomial.C ((∑ s : Sym (Fin m) d,
      (s.1.map (fun t : Fin m => c4c93_z (t.val + 1))).prod : ℤ) : ℝ) := by
  rw [MvPolynomial.hsymm, map_sum]
  push_cast
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_multiset_prod, Multiset.map_map]
  simp only [Function.comp_def, MvPolynomial.eval_X, c4c93_x]
  symm
  rw [map_multiset_prod, Multiset.map_map, Multiset.map_map]
  rfl

private lemma c4c93_val_3_2 :
    (∑ s : Sym (Fin 3) 2, (s.1.map (fun t : Fin 3 => c4c93_z (t.val + 1))).prod) = 1 := by
  decide

private lemma c4c93_val_1_2 :
    (∑ s : Sym (Fin 1) 2, (s.1.map (fun t : Fin 1 => c4c93_z (t.val + 1))).prod) = 1 := by
  decide

private lemma c4c93_val_2_4 :
    (∑ s : Sym (Fin 2) 4, (s.1.map (fun t : Fin 2 => c4c93_z (t.val + 1))).prod) = 1 := by
  decide

private lemma c4c93_val_4_2 :
    (∑ s : Sym (Fin 4) 2, (s.1.map (fun t : Fin 4 => c4c93_z (t.val + 1))).prod) = 2 := by
  decide

private lemma c4c93_val_2_2 :
    (∑ s : Sym (Fin 2) 2, (s.1.map (fun t : Fin 2 => c4c93_z (t.val + 1))).prod) = 1 := by
  decide

private lemma c4c93_val_1_4 :
    (∑ s : Sym (Fin 1) 4, (s.1.map (fun t : Fin 1 => c4c93_z (t.val + 1))).prod) = 1 := by
  decide

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have h531 := h c4c93_x c4c93_hyp 5 3 1 (by omega) (by omega) (by omega) 0
  dsimp only at h531
  rw [c4c93_eval_hsymm 3 2, c4c93_eval_hsymm 1 2, c4c93_eval_hsymm 2 4,
      c4c93_eval_hsymm 4 2, c4c93_eval_hsymm 2 2, c4c93_eval_hsymm 1 4] at h531
  rw [c4c93_val_3_2, c4c93_val_1_2, c4c93_val_2_4,
      c4c93_val_4_2, c4c93_val_2_2, c4c93_val_1_4] at h531
  simp only [Int.cast_one, Int.cast_ofNat, map_one, mul_one,
    Polynomial.coeff_sub, Polynomial.coeff_one_zero, Polynomial.coeff_C_zero] at h531
  linarith
