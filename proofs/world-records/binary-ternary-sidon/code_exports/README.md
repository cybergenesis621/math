# Exported Binary Linear Code Parity-Check Matrices (Magma & Plain-Text)

Generated directly by `verify/verify_sidon_codes.py --export-codes` from the
exact Sidon witness sets in `../witnesses/`.

Each binary Sidon set $S \subset \mathbb{F}_2^t$ of size $n$ yields:
- Extended code **`[n, n - (t + 1), 6]_2`** with `(t + 1) x n` parity-check matrix $H_{\text{ext}}$ (top row all-1s, columns = $S$).
- Punctured code **`[n - 1, n - (t + 1), 5]_2`** with `t x (n - 1)` parity-check matrix $H_{\text{punc}}$ (columns = $(S \oplus s_0) \setminus \{0\}$).

*(Note: Markus Grassl's online `codetables.de` tables cover binary linear codes up to $n \le 256$;
these exports use standard Magma `LinearCode` / binary parity-check format for lengths $287 \le n \le 4188$.)*

| Sidon Ambient | Size $n$ | Distance-6 Code | Distance-5 Code | Parity-Check Matrix File | Magma Verification Script |
|---:|---:|---|---|---|---|
| $\mathbb{F}_2^{17}$ | `288` | `[288, 270, 6]_2` | `[287, 270, 5]_2` | [`H_ext_n288_k270_d6_F2_17.txt`](H_ext_n288_k270_d6_F2_17.txt) | [`verify_code_n288_k270_d6.m`](verify_code_n288_k270_d6.m) |
| $\mathbb{F}_2^{19}$ | `555` | `[555, 535, 6]_2` | `[554, 535, 5]_2` | [`H_ext_n555_k535_d6_F2_19.txt`](H_ext_n555_k535_d6_F2_19.txt) | [`verify_code_n555_k535_d6.m`](verify_code_n555_k535_d6.m) |
| $\mathbb{F}_2^{21}$ | `1078` | `[1078, 1056, 6]_2` | `[1077, 1056, 5]_2` | [`H_ext_n1078_k1056_d6_F2_21.txt`](H_ext_n1078_k1056_d6_F2_21.txt) | [`verify_code_n1078_k1056_d6.m`](verify_code_n1078_k1056_d6.m) |
| $\mathbb{F}_2^{23}$ | `2119` | `[2119, 2095, 6]_2` | `[2118, 2095, 5]_2` | [`H_ext_n2119_k2095_d6_F2_23.txt`](H_ext_n2119_k2095_d6_F2_23.txt) | [`verify_code_n2119_k2095_d6.m`](verify_code_n2119_k2095_d6.m) |
| $\mathbb{F}_2^{25}$ | `4188` | `[4188, 4162, 6]_2` | `[4187, 4162, 5]_2` | [`H_ext_n4188_k4162_d6_F2_25.txt`](H_ext_n4188_k4162_d6_F2_25.txt) | [`verify_code_n4188_k4162_d6.m`](verify_code_n4188_k4162_d6.m) |
