"""Negative tests for accepting incomplete, failed or altered verification records."""
from pathlib import Path
import io,sys,tempfile,unittest
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'scripts'))
from common import check_order,certificate_blocks,digest_stream

class VerificationGuards(unittest.TestCase):
    def test_complete_requires_exact_counts(self):
        good='orderS 6 part 0/1: structures=1 checked=1 failed=0 missing=0 ok=true\nexit 0\n'
        check_order(good,6,0,1,1,1,0)
        with self.assertRaises(ValueError):check_order(good,6,0,1,2,2,0)
    def test_unknown_or_failed_check_rejected(self):
        bad='orderS 6 part 0/1: structures=1 checked=0 failed=1 missing=1 ok=false\nfirst failure: solver exit 0\n'
        with self.assertRaises(ValueError):check_order(bad,6,0,1,1,1,1)
    def test_missing_case_is_not_complete(self):
        partial='orderS 24 part 0/35: structures=49964 checked=1 failed=0 missing=49963 ok=false\nexit 1\n'
        check_order(partial,24,0,35,49964,1,1)
        with self.assertRaises(ValueError):check_order(partial,24,0,35,49964,49964,1)
    def test_unexpected_process_exit_rejected(self):
        good='orderS 6 part 0/1: structures=1 checked=1 failed=0 missing=0 ok=true\n'
        for code in [1,10,20,137]:
            with self.subTest(code=code),self.assertRaises(ValueError):check_order(good,6,0,1,1,1,code)
    def test_ambiguous_or_absent_summary_rejected(self):
        good='orderS 6 part 0/1: structures=1 checked=1 failed=0 missing=0 ok=true\n'
        for text in ['',good+good]:
            with self.assertRaises(ValueError):check_order(text,6,0,1,1,1,0)
    def test_unresolved_or_truncated_supplement_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            p=Path(tmp)/'test.cert'
            for content in ['S 1 0,1,2\nU\n','S 1 0,1,2\n','S 1 0,1,2\nK 1 -1\nE\n']:
                p.write_text(content)
                with self.assertRaises(ValueError):certificate_blocks(p)
    def test_byte_changes_detected(self):
        self.assertNotEqual(digest_stream(io.BytesIO(b'accepted\n')),digest_stream(io.BytesIO(b'accepted')))

if __name__=='__main__':unittest.main()
