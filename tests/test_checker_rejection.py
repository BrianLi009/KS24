"""Exercise the built Lean wrapper's rejection of UNKNOWN, SAT and invalid LRAT.

No real SAT solving or original graph search is performed by these tests.
"""
from pathlib import Path
import os,subprocess,tempfile,unittest
ROOT=Path(__file__).resolve().parents[1]
CHECKER=Path(os.environ.get('SKYCHECK',ROOT/'lean/.lake/build/bin/skycheck'))

@unittest.skipUnless(CHECKER.is_file(),'Build skycheck to run executable rejection tests')
class CheckerRejection(unittest.TestCase):
    def check_bad_solver(self,code):
        with tempfile.TemporaryDirectory() as tmp:
            d=Path(tmp);(d/'library.txt').write_text('')
            (d/'levels').write_text('L 0\nL 2 0,1,2 3,4,5\n')
            (d/'input.cert').write_text('S 2 0,1,2 3,4,5\nE\n')
            solver=d/'solver';solver.write_text('#!/bin/sh\n: > "$2"\nexit '+str(code)+'\n');solver.chmod(0o755)
            env=os.environ.copy();env.pop('SKY_KPART',None);env.pop('SKY_KPARTS',None)
            p=subprocess.run([str(CHECKER),'orderS','6',str(d/'library.txt'),str(d/'levels'),str(d/'input.cert'),str(solver),str(d),'0','1'],env=env,text=True,capture_output=True,timeout=30)
            self.assertEqual(p.returncode,1,p.stdout+p.stderr)
            if code == 20:
                # Empty proof may be rejected by the parser before a summary is emitted.
                self.assertNotIn('checked=1',p.stdout)
                self.assertTrue(p.stderr or 'LRAT check failed' in p.stdout)
            else:
                self.assertIn('structures=1 checked=0 failed=1 missing=1 ok=false',p.stdout)
                self.assertIn('solver exit '+str(code),p.stdout)
    def test_unknown_rejected(self):self.check_bad_solver(0)
    def test_sat_rejected(self):self.check_bad_solver(10)
    def test_unsat_without_valid_proof_rejected(self):self.check_bad_solver(20)
if __name__=='__main__':unittest.main()
