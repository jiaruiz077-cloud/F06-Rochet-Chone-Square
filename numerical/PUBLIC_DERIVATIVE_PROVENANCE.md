# Public Derivative Provenance & Sanitization Ledger (`v1.0.0`)

This public distribution (`v1.0.0` candidate) is derived from the frozen private release archive `f06_v1_rc6_release_20261207.zip` (`861` files, `76,756,891` bytes, SHA-256 `5ea8b11a4b3c77837e63684e71e587496f9f5022fb6add317eaf76643e4135a8`).

## 1. Distinction Between Private Originals and Public Derivatives

- **Private Frozen Historical Recovery Package (`a77772f7...`)**: Archived separately under `F06_RC6_HISTORICAL_NUMERICAL_CERTIFICATE_RECOVERY_20261207.zip` (SHA-256 `a77772f7f5a148c7f8e0ea193fe62f5691a9c62e2251774f0f78742106b8fc2e`, `149/149` private original SHA-256s listed in original `PACKAGE_SHA256.txt`, SHA-256 `9583991ba9203cfeff8869ab06d6c76bbdda2320f4877498a67f6a0672892fc`).
- **Public Derivative `numerical/historical_recovery/` (`v1.0.0`)**: Preserves **145 / 149** files byte-identically to the private original (`100%` of Python scripts, raw meshes, exact rational certificates, LF/CRLF comparison fixtures, and logs). Only the **4** non-code documentation/catalog files listed below were sanitized to remove `5` private Google Drive/Docs URLs and bare archive IDs; `numerical/historical_recovery/PACKAGE_SHA256.txt` (`eb407b62f83df1479ffb6f2ed41f66e394057ccee6147f698c5df0d18d78dc7e`, **`149/149` public derivative verifiable**) records the updated checksums of those 4 sanitized docs plus the 145 untouched bytes.
- **Private Round 4 Archive (`7144053d...`)**: Archived upstream `F06-Round4-Strict-Certificate-Archive` (SHA-256 `7144053dad10532142bc8e2b600c5c3b919e622322f82253b0a31ec1a7d3024b`). `numerical/round4_anchor/ROUND4_FULL_SHA256SUMS.txt` preserves the exact pre-sanitization upstream checksums (including original unsanitized `README.md` and `REPORT.md` hashes inside that Round 4 manifest).

## 2. Exact Checksum Mapping of the 5 Sanitized Files (`numerical/`)

| Path (Public Derivative) | Content Scrubbed | Private `rc6` SHA-256 (Pre-Sanitization) | Public `v1.0.0` SHA-256 (Post-Sanitization) |
| :--- | :--- | :--- | :--- |
| `numerical/historical_recovery/README.md` | Bare Drive archive ID on line 19 | `e88bd606219b254c63e4516e86bc08a5576b4a4b31215ba96e5c1352f0ddb6ff` | `d895c518ee2cde06577bdf28209c5404c53c434ca0431675caa2b80c775186f0` |
| `numerical/historical_recovery/original/source_catalog.json` | 2 private Google Docs URLs + 4 bare `drive_id` fields | `19013c2eccf28237cc58f5ed7ee2d3d8463fc18af29aed285ade04fe05ea61df` | `bdcc38f45883c996226b0126cc944499c4e4810b055d05e400aba0b6a531c373` |
| `numerical/historical_recovery/r4/README.md` | Private Google Drive folder URL on line 53 | `510f684158a2ac21e54e772863d45f05dbd23635029570528757f5627b979368` | `bba71e75ecee82fcba66238e6cdbdb603c56f3717dda45a9467ef9542f22d03e` |
| `numerical/historical_recovery/r4/REPORT.md` | 3 private Google Drive/Docs URLs on line 12 | `fec83e512191bd117d428dbfaa3e7d66555f01e91d91858d8b42edd9c36d24cf` | `c801b3d6592cca251093024f8e46b8dde694ddb691e92d61e016ff98f427ea1f` |
| `numerical/round4_anchor/README.md` | Bare Drive archive ID on line 5 | `93da8d2a90d6986f458ae972666669f3897a3526cd5a577a16a44c89bd22a3f2` | `91939e0d2360b94bd8d92db8c0dee8d9a220850dbf1092780ddda92b70f3c0bf` |
