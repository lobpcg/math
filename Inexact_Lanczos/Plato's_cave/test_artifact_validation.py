"""Regression tests for PDF structures that defeat raw-byte inspection."""
from pathlib import Path
import unittest
from unittest.mock import patch
import validate_updated_artifacts as validator

FIXTURES=Path(__file__).resolve().parent/'tests'/'fixtures'


class PdfInspectionTests(unittest.TestCase):
    def test_compressed_object_stream_pages(self):
        info=validator.inspect_pdf(FIXTURES/'compressed_two_pages.pdf')
        self.assertEqual(info['pages'],2)
        self.assertEqual(info['inspector'],'PyMuPDF')
        self.assertFalse(info['has_raster_images'])

    def test_escaped_image_name(self):
        info=validator.inspect_pdf(FIXTURES/'escaped_image_name.pdf')
        self.assertTrue(info['has_raster_images'])
        self.assertGreater(info['raster_image_resources'],0)

    def test_inline_image_without_resource(self):
        info=validator.inspect_pdf(FIXTURES/'inline_image.pdf')
        self.assertEqual(info['raster_image_resources'],0)
        self.assertGreater(info['displayed_raster_images'],0)
        self.assertTrue(info['has_raster_images'])

    def test_missing_parser_fails_explicitly(self):
        with patch.object(validator,'fitz',None):
            with self.assertRaisesRegex(RuntimeError,'requires PyMuPDF'):
                validator.inspect_pdf(FIXTURES/'compressed_two_pages.pdf')


class CitationInspectionTests(unittest.TestCase):
    def test_introduction_only_key_and_multiline_body_locator(self):
        text = r"""
        \section{Introduction}
        Context \cite{Historical}. % \cite{Unused}
        \section{Proof}
        Identity \cite[Theorem~2.1,
        eq.~(3)]{Technical}.
        """
        self.assertEqual(validator.citation_keys(text,'sample'),{'Historical','Technical'})

    def test_missing_body_locator_after_introduction(self):
        with self.assertRaises(AssertionError):
            validator.citation_keys(r'\section{Introduction}\cite{A}\appendix\cite{A}', 'sample')


if __name__=='__main__':
    unittest.main()
